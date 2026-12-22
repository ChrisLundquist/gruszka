"""Generate semantic Nat regressions. Run in the repository root.

The bad_arena_*.ndjson vectors are separate verbatim Arena fixtures.
Remove the bad_arena_ prefix to recover the original Arena file name
(e.g. bad_arena_nat-add-native.ndjson came from nat-add-native.ndjson).
"""
import json
from pathlib import Path

OUT = Path("tests/adv")

# `(x >>> k) &&& mask` is read in place, without the copy `x >>> k`, when the
# copy is past one word and the mask is not (`land_of_shift`). Rows are
# (k, mask or None for the whole shift, mask on the left, claimed value).
# good: words across a digit, at a digit, the last ones, counts at the length,
# past it and past 64 bits, masks of no bit, 64 bits and more, holes in the
# mask, the mask on either side, the whole shift after a word of it. bad: a
# wrong bit from the next digit (the mask on the right, on the left), a count
# and a mask that agree with a true statement in their low 64 bits only.
SHIFT_X = 3 ** 6057  # 9601 bits, 151 digits


def word(k, mask):
    return (SHIFT_X >> k) & mask


WIDE = next(k for k in range(61, 9000) if word(k + 64, 1))
SHIFT_MASK = {
    "good_nat_shift_mask": [(k, m, left, word(k, m)) for left in (False, True) for k, m in (
        (0, 127), (1, 1), (61, 127), (64, 255), (4541, 127), (4543, 2**64 - 1), (4480, 2**64 - 1), (4541, 0xA5A5),
        (9536, 2**64 - 1), (9537, 2**64 - 1), (9600, 3), (9601, 3), (20000, 3), (61, 0),
        (61, 2**64 + 127), (61, 2**200 - 2**100))]
    + [(k, m, left, 0) for left in (False, True) for k, m in ((2**64, 1), (2**64 + 61, 127), (2**70 + 61, 127))]
    + [(4541, None, False, SHIFT_X >> 4541), (4541, 127, False, word(4541, 127)), (64, 7, True, word(64, 7))],
    "bad_nat_shift_mask_bit": [(4541, 127, False, word(4541, 127) ^ 32)],
    "bad_nat_shift_mask_bit_mask_first": [(4541, 127, True, word(4541, 127) ^ 32)],
    "bad_nat_shift_mask_count": [(2**64 + 61, 127, False, word(61, 127))],
    "bad_nat_shift_mask_wide": [(WIDE, 2**64 + 127, False, word(WIDE, 127))],
}
assert word(61, 127)


def prelude():
    # Reuse the exported Nat, PUnit and PProd blocks, then append Bool
    # (the latter shares the Nat prefix in its original export).
    def records(filename):
        return [json.loads(s) for s in (OUT / filename).read_text().splitlines()]

    def move(obj, key=None):
        if isinstance(obj, dict):
            return {k: move(v, k) for k, v in obj.items()}
        if isinstance(obj, list):
            return [move(v, key) for v in obj]
        if isinstance(obj, int):
            if key in ("ie", "type", "body", "fn", "arg", "rhs") and obj >= 36:
                return obj + 46
            if key in ("in", "name", "pre", "induct", "all", "ctor", "ctors") and obj >= 12:
                return obj + 14
        return obj

    return records("good_natop_real_mul.ndjson")[:117] + [
        move(r) for r in records("good_natop_beq_plain.ndjson")[51:74]
    ]


def lam(*args):
    *binders, body = args
    for name, ty in reversed(binders):
        body = ("lam", name, ty, body)
    return body


def arrow(*args):
    *domains, body = args
    for ty in reversed(domains):
        body = ("forallE", "_", ty, body)
    return body


def generate(case):
    lines = prelude()
    terms = {}
    next_term = 1 + max(r.get("ie", 0) for r in lines)
    next_name = 1 + max(r.get("in", 0) for r in lines)
    names = {"Nat": 1, "Bool": 26, "false": 27, "true": 28, "S": 3,
             "R": 5, "B": 29, "Prod": 17, "pair": 21}

    def term(expr, ctx=()):
        nonlocal next_term
        if isinstance(expr, int):
            obj = {"natVal": str(expr)}
        elif expr == "Prop":
            obj = {"sort": 0}
        elif isinstance(expr, str):
            if expr in ctx:
                obj = {"bvar": ctx.index(expr)}
            else:
                levels = {"R": [1], "B": [1], "Prod": [1, 1], "pair": [1, 1]}
                obj = {"const": {"name": names[expr], "us": levels.get(expr, [])}}
        elif expr[0] in ("lam", "forallE"):
            k, var, ty, body = expr
            obj = {k: {"name": 4, "type": term(ty, ctx), "body": term(body, (var,) + ctx), "binderInfo": "default"}}
        elif expr[0] == "proj":
            obj = {"proj": {"typeName": 17, "idx": expr[1], "struct": term(expr[2], ctx)}}
        else:
            fn = expr[0] if len(expr) == 2 else expr[:-1]
            obj = {"app": {"fn": term(fn, ctx), "arg": term(expr[-1], ctx)}}
        key = json.dumps(obj)
        if key not in terms:
            terms[key] = next_term
            lines.append({"ie": next_term, **obj})
            next_term += 1
        return terms[key]

    def declare(name, ty, body, kind="def"):
        nonlocal next_name
        idx = next_name
        next_name += 1
        names[name] = idx
        lines.append({"in": idx, "str": {"pre": 1, "str": name}})
        decl = {"name": idx, "all": [idx], "type": term(ty), "value": term(body), "levelParams": []}
        if kind == "def":
            decl.update(hints={"regular": 1}, safety="safe")
        lines.append({kind: decl})

    n, b = "Nat", "Bool"
    binary = arrow(n, n, n)
    x, y = ("x", n), ("y", n)

    def rec(ty, base, step, arg):
        return ("R", lam(("_", n), ty), base, lam(("k", n), ("ih", ty), step), arg)

    def cond(test, yes, no, ty=n):
        return ("B", lam(("_", b), ty), no, yes, test)

    # A probe requires the actual value at Nat(op) to be definitionally
    # equal to the arithmetic result. Only the last theorem should fail.
    def probe(op, left, right, want):
        p = ("P", arrow(n, "Prop"))
        hyp = ("P", want)
        ty = ("forallE", *p, arrow(hyp, ("P", (op, left, right))))
        declare("probe", ty, lam(p, ("h", hyp), "h"), "thm")
        kind = "good" if case.startswith("valid") else "bad"
        path = OUT / f"{kind}_natop_{case}.ndjson"
        path.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in lines))

    declare("down", arrow(n, n), lam(x, rec(n, 0, "k", "x")))
    for name in ("ble", "beq"):
        base = "true" if name == "ble" else rec(b, "true", "false", "y")
        # x+1 <= y+1 and x+1 == y+1 both recurse on x,y.
        step = lam(y, ("R", lam(("_", n), b), "false", lam(("j", n), ("_", b), ("ih", "j")), "y"))
        declare(name, arrow(n, n, b), lam(x, rec(arrow(n, b), lam(y, base), step, "x")))
    declare("add", binary, lam(x, y, rec(n, "x", ("S", "ih"), "y")))
    step = ("down", "ih")
    if case == "partial_sub":
        step = cond(("ble", "k", 7), step, 0)
    # A renamed helper and a beta redex in the candidate.
    declare("minusHelper", binary, lam(x, y, rec(n, "x", step, "y")))
    declare("sub", binary, (lam(("f", binary), "f"), "minusHelper"))
    if case == "partial_sub":
        return probe("sub", 11, 9, 2)

    # Dummy proof binders (identity on propositions) let the small
    # examples exercise the same dependent calling convention as Init.
    prop = ("forallE", "p", "Prop", arrow("p", "p"))
    proof = lam(("p", "Prop"), ("h", "p"), "h")
    h = ("h", prop)
    for name in ("div", "mod"):
        done = 0 if name == "div" else "x"
        test = "false" if case == "false_guard" else ("ble", "y", "x")
        more = ("ih", ("sub", "x", "y"), proof)
        if name == "div":
            more = ("S", more)
        branch = cond(test, done, more) if case == "swapped_branch" else cond(test, more, done)
        loop = rec(arrow(n, prop, n), lam(x, h, done), lam(x, h, branch), "fuel")
        declare(name + "Loop", arrow(n, prop, n, n, prop, n), lam(y, h, ("fuel", n), loop))
        fuel = 1 if case == "changed_fuel" else ("S", "x")
        entry = (name + "Loop", ("S", "k"), proof, fuel, "x", proof)
        if name == "mod":
            entry = cond(("ble", ("S", "k"), "x"), entry, "x")
        declare(name, binary, lam(x, y, rec(n, done, entry, "y")))
        if name == "div" and case in ("changed_fuel", "false_guard", "swapped_branch"):
            return probe("div", 6, 2, 3)

    prod = ("Prod", n, n)
    pair = ("pair", n, n)
    f = ("f", arrow(b, b, b))
    a, d = ("proj", 0, "p"), ("proj", 1, "p")
    r = ("ih", (*pair, ("div", a, 2), ("div", d, 2)), proof)
    twice = ("add", r, r)
    bit = ("f", ("beq", ("mod", a, 2), 1), ("beq", ("mod", d, 2), 1))
    branch = cond(("beq", a, 0), cond(("f", "false", "true"), d, 0),
                  cond(("beq", d, 0), cond(("f", "true", "false"), a, 0),
                       cond(bit, ("S", twice), twice)))
    st = ("p", prod)
    loop = rec(arrow(prod, prop, n), lam(st, h, 0), lam(st, h, branch), "fuel")
    declare("walk", arrow(f[1], n, n, n, n, prod, prop, n),
            lam(f, ("_", n), ("_", n), ("_", n), ("fuel", n), loop))
    declare("combine", arrow(f[1], binary),
            lam(f, x, y, ("walk", "f", 0, 0, 0, ("S", "x"), (*pair, "x", "y"), proof)))
    if case in SHIFT_MASK:
        # A word of a shifted wide number (`land_of_shift`) needs both
        # operations native. The operand is a constant, so it is worked
        # out, not written as a literal.
        both = lam(("l", b), ("r", b), cond("l", "r", "false", b))
        declare("land", binary, ("combine", both))
        declare("shiftRight", binary, lam(x, y, rec(n, "x", ("div", "ih", 2), "y")))
        names["Q"] = next_name
        next_name += 1
        lines.append({"in": names["Q"], "str": {"pre": 0, "str": "Q"}})
        lines.append({"axiom": {"name": names["Q"], "levelParams": [], "type": term(arrow(n, "Prop")), "isUnsafe": False}})
        declare("table", n, SHIFT_X)
        for i, (k, mask, left, want) in enumerate(SHIFT_MASK[case]):
            word = ("shiftRight", "table", k)
            if mask is not None:
                word = ("land", mask, word) if left else ("land", word, mask)
            hyp = ("Q", word)
            declare(f"t{i}", arrow(hyp, ("Q", want)), lam(("h", hyp), "h"), "thm")
        (OUT / f"{case}.ndjson").write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in lines))
        return

    tt = "true" if case == "wrong_bool_cell" else "false"
    xor = lam(("l", b), ("r", b), cond("l", cond("r", tt, "true", b), "r", b))
    declare("xor", binary, ("combine", xor))
    probe("xor", 3, 1, 2)


if __name__ == "__main__":
    for case in ("partial_sub", "changed_fuel", "false_guard", "swapped_branch",
                 "wrong_bool_cell", "valid_beta_renamed", *SHIFT_MASK):
        generate(case)
