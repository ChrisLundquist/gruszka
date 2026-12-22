"""Generate byte-literal fixtures from the existing small Nat/Char/List exports."""
import json
from pathlib import Path

OUT = Path("tests/adv")
N, U, B = "Nat", "UInt8", "ByteArray"
L = ("List", U)


def bind(tag, args, body):
    for x, ty in reversed(args):
        body = (tag, x, ty, body)
    return body


def lam(*args):
    return bind("lam", args[:-1], args[-1])


def arrow(*args):
    return bind("forallE", [("_", t) for t in args[:-1]], args[-1])


class Export:
    def __init__(self, bad_nil):
        base = "bad_string_literal_list_nil_needs_false" if bad_nil else "good_string_literal_expansion"
        self.lines = []
        for line in (OUT / f"{base}.ndjson").read_text().splitlines():
            r = json.loads(line)
            self.lines.append(r)
            if r.get("inductive", {}).get("types", [{}])[0].get("name") == 36:
                break
        self.ie = max(r.get("ie", 0) for r in self.lines) + 1
        self.names = {"Nat": 1, "Nat.succ": 3, "Nat.rec": 9, "False": 20, "Char": 32,
                      "List": 36, "List.nil": 37, "List.cons": 38, "List.rec": 39}
        self.next_name = 40
        self.terms = {}

    def name(self, label):
        parent, _, last = label.rpartition(".")
        i = self.next_name
        self.next_name += 1
        self.names[label] = i
        self.lines.append({"in": i, "str": {"pre": self.names[parent] if parent else 0, "str": last}})
        return i

    def term(self, e, ctx=()):
        def t(arg):
            return self.term(arg, ctx)

        if isinstance(e, int):
            obj = {"natVal": str(e)}
        elif isinstance(e, bytes):
            obj = {"byteArrayVal": e.hex()}
        elif isinstance(e, str):
            if e in ctx:
                obj = {"bvar": ctx.index(e)}
            elif e in ("Type", "Prop", "TypeU", "SortU", "SortV"):
                obj = {"sort": {"Type": 1, "Prop": 0, "TypeU": 4, "SortU": 2, "SortV": 3}[e]}
            else:
                levels = {"List.rec": [1, 0], "Nat.rec": [1], "List": [0], "Array": [0],
                          "List.nil": [0], "List.cons": [0], "Array.mk": [0]}
                if e.endswith("@u"):
                    levels[e] = [2]
                obj = {"const": {"name": self.names[e.removesuffix("@u")], "us": levels.get(e, [])}}
        elif e[0] == "str":
            obj = {"strVal": e[1]}
        elif e[0] in ("lam", "forallE"):
            k, var, ty, body = e
            obj = {k: {"name": 12, "type": t(ty), "body": self.term(body, (var,) + ctx), "binderInfo": "default"}}
        elif e[0] == "proj":
            obj = {"proj": {"typeName": self.names[e[1]], "idx": e[2], "struct": t(e[3])}}
        else:
            fn = e[0] if len(e) == 2 else e[:-1]
            obj = {"app": {"fn": t(fn), "arg": t(e[-1])}}
        key = json.dumps(obj)
        if key not in self.terms:
            self.terms[key] = self.ie
            self.lines.append({"ie": self.ie, **obj})
            self.ie += 1
        return self.terms[key]

    def declare(self, label, ty, body, kind="def"):
        idx = self.name(label)
        d = dict(name=idx, all=[idx], type=self.term(ty), value=self.term(body), levelParams=[])
        if kind == "def":
            d.update(hints={"regular": 1}, safety="safe")
        self.lines.append({kind: d})

    def structure(self, label, *fields):
        """One constructor and its actual dependent recursor, including extra fields."""
        i, mk, rec = (self.name(label + suffix) for suffix in ("", ".mk", ".rec"))
        poly = label == "Array"
        ps = [("a", "TypeU")] if poly else []
        us = [10] if poly else []
        args = ["a"] if poly else []
        fs = [(f"x{k}", ty) for k, ty in enumerate(fields)]
        xs = [x for x, _ in fs]
        ty = ("Array@u", "a") if poly else label
        ctor = (label + ".mk" + ("@u" if poly else ""), *args, *xs)
        motive = ("m", arrow(ty, "SortV" if poly else "SortU"))
        minor = ("f", bind("forallE", fs, ("m", ctor)))
        typ = self.term(bind("forallE", ps, "TypeU" if poly else "Type"))
        cty = self.term(bind("forallE", ps + fs, ty))
        rty = self.term(bind("forallE", ps + [motive, minor, ("z", ty)], ("m", "z")))
        rhs = self.term(bind("lam", ps + [motive, minor] + fs, ("f", *xs)))
        common = dict(numParams=len(ps), isUnsafe=False)
        self.lines.append({"inductive": {
            "types": [dict(**common, name=i, all=[i], type=typ, levelParams=us, ctors=[mk],
                           numIndices=0, numNested=0, isRec=False, isReflexive=False)],
            "ctors": [dict(**common, name=mk, type=cty, levelParams=us, induct=i, cidx=0, numFields=len(fs))],
            "recs": [dict(**common, name=rec, type=rty, levelParams=([21, 10] if poly else [10]), all=[i], numIndices=0,
                          numMotives=1, numMinors=1, k=False, rules=[dict(ctor=mk, nfields=len(fs), rhs=rhs)])]}})

    def probe(self, ty, lhs, rhs):
        p = ("P", arrow(ty, "Prop"))
        hyp = ("P", rhs)
        self.declare("byteProbe", ("forallE", *p, arrow(hyp, ("P", lhs))), lam(p, ("h", hyp), "h"), "thm")

    def save(self, case):
        path = OUT / f"{case}.ndjson"
        path.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in self.lines))


def operations(e, case):
    # Both operations precede UInt8.ofNat, as in Arena 148 and 150.
    a, i, x, t = ("a", B), ("i", N), ("x", U), ("t", L)
    data = ("proj", "Array", 0, ("proj", B, 0, "a"))

    def fold(ty, base, step):
        return ("List.rec", U, lam(t, ty), base, lam(x, t, ("ih", ty), step), data)

    size = fold(N, 0, "ih" if case == "size" else ("Nat.succ", "ih"))
    e.declare("ByteArray.size", arrow(B, N), lam(a, size))

    # The helper differs on exactly one byte (1), with identical signatures.
    def nat_rec(at_zero, at_succ, n):
        return ("Nat.rec", lam(("_", N), N), at_zero, lam(("k", N), ("r", N), at_succ), n)

    one_bad = nat_rec(0, nat_rec(0, "n", "k"), "n")
    e.declare("readByte", arrow(N, N), lam(("n", N), one_bad if case == "one" else "n"))
    head = 0 if case == "get" else ("readByte", ("proj", U, 0, "x"))
    step = lam(i, nat_rec(head, ("ih", "k"), "i"))
    read = fold(arrow(N, N), lam(i, 1 if case == "oob" else 0), step)
    e.declare("ByteArray.getAsNat!", arrow(B, N, N), lam(a, read))
    value = 0 if case == "of_nat" else "n"
    e.declare("UInt8.ofNat", arrow(N, U), lam(("n", N), ("UInt8.mk", value)))


def generate(case, good=False):
    e = Export(case == "nil_false")
    e.structure(U, N)
    array_fields = [("List@u", "a")]
    if case == "array_extra":
        array_fields.append("False")
    if case == "array_changed":
        array_fields = ["a"]
    e.structure("Array", *array_fields)
    byte_fields = [("Array", U)]
    if case == "byte_extra":
        byte_fields.append("False")
    if case == "byte_changed":
        byte_fields = ["False"]
    e.structure(B, *byte_fields)
    if case.startswith(("array_", "byte_", "nil_", "of_nat_type")):
        if case == "of_nat_type":
            e.declare("UInt8.ofNat", arrow(N, "False", U), lam(("n", N), ("h", "False"), ("UInt8.mk", "n")))
        else:
            e.declare("UInt8.ofNat", arrow(N, U), "UInt8.mk")
        e.declare("byteProbe", B, b"")
    elif case in ("disagree", "utf8", "invalid_utf8", "confusion", "late_of_list"):
        e.declare("UInt8.ofNat", arrow(N, U), "UInt8.mk")
        s = ("str", "a")
        if case == "invalid_utf8":
            e.declare("IsValidUTF8", arrow(B, "Prop"), lam(("b", B), "False"))
            e.structure("String", B, ("IsValidUTF8", "x0"))
            e.declare("byteProbe", "False", ("proj", "String", 1, s), "thm")
        else:
            e.structure("String", B)
            if case == "late_of_list":
                e.declare("byteProbe", "String", s)
            data = b"a" if case == "utf8" else b"b"
            chars = ("List", "Char")
            e.declare("String.ofList", arrow(chars, "String"), lam(("cs", chars), ("String.mk", data)))
            if case == "confusion":
                e.declare("samePayload", B, b"a")
                e.declare("byteProbe", B, s)
            elif case != "late_of_list":
                e.probe(B, ("proj", "String", 0, s), data if good else b"a")
    else:
        operations(e, case)
        data = bytes([1, 0, 255])
        get = "ByteArray.getAsNat!"
        if case == "string_only":
            # No tag 20, including in the body of String.ofList.
            e.structure("String", B)
            chars = ("List", "Char")
            one = ("List.cons", U, ("UInt8.ofNat", 97), ("List.nil", U))
            mk = ("ByteArray.mk", ("Array.mk", U, one))
            e.declare("String.ofList", arrow(chars, "String"), lam(("cs", chars), ("String.mk", mk)))
            e.probe(N, (get, ("proj", "String", 0, ("str", "a")), 0), 97)
        elif case == "size":
            e.probe(N, ("ByteArray.size", data), 0 if good else len(data))
        elif case == "oob":
            e.probe(N, (get, data, len(data)), 1 if good else 0)
        elif case == "huge":
            e.probe(N, (get, data, 2**100), 0)
        elif case == "proof":
            # ByteArray literal occurs only in a local proof annotation.
            p = ("P", arrow(N, "Prop"))
            h = ("h", ("P", 1))
            e.declare("byteProbe", bind("forallE", [p, h], ("P", 1)),
                      lam(p, h, (lam(("v", ("P", (get, data, 0))), "v"), "h")), "thm")
        else:
            e.probe(N, (get, data, 0), 0 if good and case != "native" else 1)
    e.save(("good" if good else "bad") + "_bytes_" + case)


if __name__ == "__main__":
    for name in ("size", "get", "oob", "one", "of_nat", "disagree"):
        generate(name)
        generate(name, True)
    for name in ("array_extra", "array_changed", "byte_extra", "byte_changed", "nil_false",
                 "of_nat_type", "invalid_utf8", "confusion", "late_of_list"):
        generate(name)
    for name in ("native", "huge", "utf8", "proof", "string_only"):
        generate(name, True)
