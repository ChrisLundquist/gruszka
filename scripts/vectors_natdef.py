# Vectors for the check of a Nat operation's definition against the
# arithmetic the kernel computes natively (src/kernel/tc/natdef.rs):
#
#   python3 scripts/vectors_natdef.py tests/adv
#
# Every file is a small export written here from nothing: Nat and Bool with
# their recursors, a few propositions, the operations by `Nat.rec`, and a
# theorem that needs the native arithmetic.
#
# bad_natdef_*: an operation whose body computes something else. Most end
# in `contradiction : ∀ (p : Prop), p` with no axiom, which a kernel that
# trusts the definition accepts: a lemma over a free variable holds by
# unfolding the forged body, and its instance at a literal is read through
# the native arithmetic. The others break a rule of the check without an
# inconsistency in the file. Each must be rejected at the operation.
#
# good_natdef_*: the operations with honest bodies, and theorems that hold
# only by the native arithmetic or by unfolding. They must stay accepted.
#
# At the end, vectors of earlier suites that defined operations by
# placeholders, written again with honest definitions.
import json, os, sys

META = '{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"x","version":"4.36.0"}}}'


class W:
    """An export under construction. Terms are tuples over names:
    ("c", name, levels...), ("v", binder), ("app", f, a, ...),
    ("lam" | "pi", binder, type, body[, binderInfo]), ("sort", level),
    ("nat", n); a level is 0, ("succ", l) or ("param", name)."""

    def __init__(s):
        s.lines = [META]; s.names = {"": 0}; s.exprs = {}; s.levels = {0: 0}

    def name(s, txt):
        if txt in s.names: return s.names[txt]
        pre, _, last = txt.rpartition(".")
        p = s.name(pre)
        i = len(s.names); s.names[txt] = i
        s.lines.append(json.dumps({"in": i, "str": {"pre": p, "str": last}}))
        return i

    def level(s, l):
        if l in s.levels: return s.levels[l]
        if l[0] == "succ": o = {"succ": s.level(l[1])}
        else: o = {"param": s.name(l[1])}
        i = len(s.levels); s.levels[l] = i
        o["il"] = i; s.lines.append(json.dumps(o))
        return i

    def ex(s, key, o):
        if key in s.exprs: return s.exprs[key]
        i = len(s.exprs); s.exprs[key] = i
        o["ie"] = i; s.lines.append(json.dumps(o))
        return i

    def term(s, t, ctx=()):
        k = t[0]
        if k == "v":
            i = len(ctx) - 1 - max(j for j, n in enumerate(ctx) if n == t[1])
            return s.ex(("bvar", i), {"bvar": i})
        if k == "sort":
            l = s.level(t[1]); return s.ex(("sort", l), {"sort": l})
        if k == "c":
            n = s.name(t[1]); us = [s.level(l) for l in t[2:]]
            return s.ex(("const", n, tuple(us)), {"const": {"name": n, "us": us}})
        if k == "nat":
            return s.ex(("nat", t[1]), {"natVal": str(t[1])})
        if k == "app":
            f = s.term(t[1], ctx)
            for a in t[2:]:
                a = s.term(a, ctx); f = s.ex(("app", f, a), {"app": {"fn": f, "arg": a}})
            return f
        bi = t[4] if len(t) > 4 else "default"
        ty = s.term(t[2], ctx); body = s.term(t[3], ctx + (t[1],))
        tag = "lam" if k == "lam" else "forallE"
        return s.ex((tag, ty, body, t[1], bi), {tag: {"name": s.name(t[1]), "type": ty, "body": body, "binderInfo": bi}})

    def defn(s, name, ty, val, lp=()):
        n = s.name(name)
        s.lines.append(json.dumps({"def": {"name": n, "levelParams": [s.name(p) for p in lp], "type": s.term(ty), "value": s.term(val),
                                           "hints": {"regular": 1}, "safety": "safe", "all": [n]}}))

    def thm(s, name, ty, val):
        n = s.name(name)
        s.lines.append(json.dumps({"thm": {"name": n, "levelParams": [], "type": s.term(ty), "value": s.term(val), "all": [n]}}))

    def axiom(s, name, ty):
        s.lines.append(json.dumps({"axiom": {"name": s.name(name), "levelParams": [], "type": s.term(ty), "isUnsafe": False}}))

    def inductive(s, name, ctors, rec_type, rules, is_rec):
        """A type `name : Type` with no parameters or indices; `ctors` are
        (name, type, fields), `rules` the recursor's right sides."""
        n = s.name(name); r = s.name(name + ".rec")
        cs = [{"name": s.name(c), "induct": n, "cidx": i, "numParams": 0, "numFields": f, "type": s.term(t), "levelParams": [], "isUnsafe": False}
              for i, (c, t, f) in enumerate(ctors)]
        rec = {"name": r, "levelParams": [s.name("u")], "type": s.term(rec_type), "numParams": 0, "numIndices": 0, "numMotives": 1,
               "numMinors": len(ctors), "k": False, "isUnsafe": False, "all": [n],
               "rules": [{"ctor": c["name"], "nfields": c["numFields"], "rhs": s.term(rhs)} for c, rhs in zip(cs, rules)]}
        ty = {"name": n, "levelParams": [], "type": s.term(("sort", ("succ", 0))), "numParams": 0, "numIndices": 0, "all": [n],
              "ctors": [c["name"] for c in cs], "isRec": is_rec, "isReflexive": False, "isUnsafe": False, "numNested": 0}
        s.lines.append(json.dumps({"inductive": {"types": [ty], "ctors": cs, "recs": [rec]}}))

    def save(s, path):
        open(path, "w").write("\n".join(s.lines) + "\n")


def c(n, *ls): return ("c", n) + ls
def v(n): return ("v", n)
def app(f, *a): return ("app", f) + a
def lam(n, t, b): return ("lam", n, t, b)
def pi(n, t, b, bi="default"): return ("pi", n, t, b, bi)
def lams(bs, body):
    for n, t in reversed(bs): body = lam(n, t, body)
    return body
def pis(bs, body):
    for n, t in reversed(bs): body = pi(n, t, body)
    return body

U = ("param", "u"); ONE = ("succ", 0)
PROP = ("sort", 0); SORT_U = ("sort", U)
NAT = c("Nat"); BOOL = c("Bool"); ZERO = c("Nat.zero"); TRUE = c("Bool.true"); FALSE = c("Bool.false")
def succ(x): return app(c("Nat.succ"), x)
def lit(n): return ("nat", n)
NN = pi("a", NAT, NAT)                  # Nat → Nat
NNN = pi("a", NAT, pi("b", NAT, NAT))   # Nat → Nat → Nat
NNB = pi("a", NAT, pi("b", NAT, BOOL))  # Nat → Nat → Bool


def nat_block(w):
    mot = pi("t", NAT, SORT_U)
    step = pis([("n", NAT), ("n_ih", app(v("motive"), v("n")))], app(v("motive"), succ(v("n"))))
    minors = [("zero", app(v("motive"), ZERO)), ("succ", step)]
    rec_type = pi("motive", mot, pis(minors + [("t", NAT)], app(v("motive"), v("t"))), "implicit")
    head = [("motive", mot)] + minors
    ih = app(c("Nat.rec", U), v("motive"), v("zero"), v("succ"), v("n"))
    w.inductive("Nat", [("Nat.zero", NAT, 0), ("Nat.succ", NN, 1)], rec_type,
                [lams(head, v("zero")), lams(head + [("n", NAT)], app(v("succ"), v("n"), ih))], True)


def bool_block(w):
    mot = pi("t", BOOL, SORT_U)
    minors = [("false", app(v("motive"), FALSE)), ("true", app(v("motive"), TRUE))]
    rec_type = pi("motive", mot, pis(minors + [("t", BOOL)], app(v("motive"), v("t"))), "implicit")
    head = [("motive", mot)] + minors
    w.inductive("Bool", [("Bool.false", BOOL, 0), ("Bool.true", BOOL, 0)], rec_type, [lams(head, v("false")), lams(head, v("true"))], False)


_depth = [0]


def nrec(motive_ty, zero, step, major):
    """Nat.rec.{1} with the constant motive `fun _ => motive_ty`; `step` is
    a function of the predecessor and the recursive result. Their binders
    are named by how deep the recursion is nested in other steps, so that
    an inner one cannot capture them and a definition's names do not
    depend on what else this script writes."""
    _depth[0] += 1
    n, ih = f"n{_depth[0]}", f"ih{_depth[0]}"
    st = lams([(n, NAT), (ih, motive_ty)], step(v(n), v(ih)))
    _depth[0] -= 1
    return app(c("Nat.rec", ONE), lam("t", NAT, motive_ty), zero, st, major)


def brec(motive_ty, f, t, major):
    return app(c("Bool.rec", ONE), lam("t", BOOL, motive_ty), f, t, major)


# Propositions without an inductive type: Absurd proves everything.
ABSURD = pi("p", PROP, v("p"))
TOP = pi("p", PROP, pi("h", v("p"), v("p")))
TOP_PROOF = lams([("p", PROP), ("h", v("p"))], v("h"))


def props(w, with_bool):
    w.defn("Absurd", PROP, ABSURD)
    w.defn("Top", PROP, TOP)
    w.thm("top", c("Top"), TOP_PROOF)
    # IsZero 0 = Top, IsZero (n+1) = Absurd
    w.defn("IsZero", pi("n", NAT, PROP), lam("n", NAT, nrec(PROP, c("Top"), lambda n, ih: c("Absurd"), v("n"))))
    # NonZero 0 = Absurd, NonZero (n+1) = Top
    w.defn("NonZero", pi("n", NAT, PROP), lam("n", NAT, nrec(PROP, c("Absurd"), lambda n, ih: c("Top"), v("n"))))
    # IsOne 0 = Absurd, IsOne (n+1) = IsZero n
    w.defn("IsOne", pi("n", NAT, PROP), lam("n", NAT, nrec(PROP, c("Absurd"), lambda n, ih: app(c("IsZero"), n), v("n"))))
    if with_bool:
        # IsTrue false = Absurd, IsTrue true = Top
        w.defn("IsTrue", pi("b", BOOL, PROP), lam("b", BOOL, brec(PROP, c("Absurd"), c("Top"), v("b"))))
        w.defn("IsFalse", pi("b", BOOL, PROP), lam("b", BOOL, brec(PROP, c("Top"), c("Absurd"), v("b"))))


def XY(body): return lams([("x", NAT), ("y", NAT)], body)

# The operations by Nat.rec on the second argument (beq and ble on the first).
HONEST = {
    "add": (NNN, XY(nrec(NAT, v("x"), lambda n, ih: succ(ih), v("y")))),
    "pred": (NN, lam("x", NAT, nrec(NAT, ZERO, lambda n, ih: n, v("x")))),
    "sub": (NNN, XY(nrec(NAT, v("x"), lambda n, ih: app(c("Nat.pred"), ih), v("y")))),
    "mul": (NNN, XY(nrec(NAT, ZERO, lambda n, ih: app(c("Nat.add"), ih, v("x")), v("y")))),
    "pow": (NNN, XY(nrec(NAT, succ(ZERO), lambda n, ih: app(c("Nat.mul"), ih, v("x")), v("y")))),
    # shiftLeft x y: fold over y of a function of x
    "shiftLeft": (NNN, XY(app(nrec(NN, lam("a", NAT, v("a")), lambda n, ih: lam("a", NAT, app(ih, app(c("Nat.mul"), succ(succ(ZERO)), v("a")))), v("y")), v("x")))),
    "beq": (NNB, XY(app(nrec(pi("b", NAT, BOOL),
                             lam("b", NAT, nrec(BOOL, TRUE, lambda n, ih: FALSE, v("b"))),
                             lambda n, ih: lam("b", NAT, nrec(BOOL, FALSE, lambda m, _: app(ih, m), v("b"))), v("x")), v("y")))),
    "ble": (NNB, XY(app(nrec(pi("b", NAT, BOOL),
                             lam("b", NAT, TRUE),
                             lambda n, ih: lam("b", NAT, nrec(BOOL, FALSE, lambda m, _: app(ih, m), v("b"))), v("x")), v("y")))),
}
# div and mod as Lean has them, by recursion on fuel through a helper that
# tests `Nat.ble y x`, without Decidable: the helper takes two proofs (of
# Top here), and hands its second one to the recursive call.
GO = pi("y", NAT, pi("hy", c("Top"), pi("fuel", NAT, pi("x", NAT, pi("h", c("Top"), NAT)))))
def go_body(stop, step):
    """fun y hy fuel x h => Nat.rec (fun x h => 0) (fun n ih x h =>
    Bool.rec (stop x) (step (ih (sub x y) h)) (ble y x)) fuel x h"""
    m = pi("a", NAT, pi("p", c("Top"), NAT))
    def st(n, ih):
        rec = app(ih, app(c("Nat.sub"), v("a"), v("y")), v("p"))
        return lams([("a", NAT), ("p", c("Top"))], brec(NAT, stop(v("a")), step(rec), app(c("Nat.ble"), v("y"), v("a"))))
    return lams([("y", NAT), ("hy", c("Top")), ("fuel", NAT), ("x", NAT), ("h", c("Top"))],
                app(nrec(m, lams([("a", NAT), ("p", c("Top"))], ZERO), st, v("fuel")), v("x"), v("h")))
def go_call(name, fuel, x): return app(c(name), v("y"), c("top"), fuel, x, c("top"))
HONEST.update({
    "div.go": (GO, go_body(lambda x: ZERO, succ)),
    # div x y = if 1 ≤ y then go y _ (succ x) x _ else 0
    "div": (NNN, XY(brec(NAT, ZERO, go_call("Nat.div.go", succ(v("x")), v("x")), app(c("Nat.ble"), succ(ZERO), v("y"))))),
    "modCore.go": (GO, go_body(lambda x: x, lambda r: r)),
    "modCore": (NNN, XY(brec(NAT, v("x"), go_call("Nat.modCore.go", succ(v("x")), v("x")), app(c("Nat.ble"), lit(1), v("y"))))),
    # mod 0 y = 0; mod (succ n) y = if y ≤ succ n then modCore (succ n) y else succ n
    "mod": (NNN, XY(nrec(NAT, ZERO, lambda n, ih: brec(NAT, succ(n), app(c("Nat.modCore"), succ(n), v("y")), app(c("Nat.ble"), v("y"), succ(n))), v("x")))),
    "shiftRight": (NNN, XY(nrec(NAT, v("x"), lambda n, ih: app(c("Nat.div"), ih, lit(2)), v("y")))),
})
# what each operation's equations name, declared first
NEEDS = {"add": [], "pred": [], "sub": ["pred"], "mul": ["add"], "pow": ["add", "mul"], "shiftLeft": ["add", "mul"], "beq": [], "ble": [],
         "div": ["ble", "pred", "sub", "div.go"], "mod": ["ble", "pred", "sub", "modCore.go", "modCore"],
         "shiftRight": ["ble", "pred", "sub", "div.go", "div"]}
BOOL_OPS = ("beq", "ble", "div", "mod", "shiftRight")
FIRST = XY(v("x"))
CONST_TRUE = XY(TRUE)


def prelude(with_bool):
    w = W(); nat_block(w)
    if with_bool: bool_block(w)
    props(w, with_bool)
    return w


def op(w, name, body=None):
    ty, val = HONEST[name]
    w.defn("Nat." + name, ty, val if body is None else body)


def contradiction(w, lemma_ty, lemma_val, instance):
    """`lem` holds for a variable by unfolding the body; `instance` is a use
    of it at literals whose type the native arithmetic turns into Absurd."""
    w.thm("lem", lemma_ty, lemma_val)
    w.thm("contradiction", ABSURD, lams([("p", PROP)], app(instance, v("p"))))


def keeps(pred, arg, at):
    """∀ x, pred x → pred (arg x), proved by the identity, used at `at`."""
    ty = pi("x", NAT, pi("h", app(c(pred), v("x")), app(c(pred), arg(v("x")))))
    val = lams([("x", NAT), ("h", app(c(pred), v("x")))], v("h"))
    return ty, val, app(c("lem"), lit(at), c("top"))


def always(pred, arg, at):
    """∀ x, pred (arg x), proved by `top`, used at `at`."""
    return pi("x", NAT, app(c(pred), arg(v("x")))), lam("x", NAT, c("top")), app(c("lem"), at)


def N(name, *a): return app(c("Nat." + name), *a)

# name: operation, what comes before it, its forged body, the contradiction
BAD = {
    # add := fun x y => x; add x 1 unfolds to x, add 0 1 is 1
    "add_forged": ("add", [], FIRST, keeps("IsZero", lambda x: N("add", x, lit(1)), 0)),
    # right at zero, wrong at a successor: add x (succ y) = add x y
    "add_wrong_step": ("add", [], XY(nrec(NAT, v("x"), lambda n, ih: ih, v("y"))), keeps("IsZero", lambda x: N("add", x, lit(1)), 0)),
    # sub := fun x y => x; sub 1 1 is 0
    "sub_forged": ("sub", ["pred"], FIRST, keeps("NonZero", lambda x: N("sub", x, lit(1)), 1)),
    # mul := fun x y => x; mul 1 0 is 0
    "mul_forged": ("mul", ["add"], FIRST, keeps("NonZero", lambda x: N("mul", x, lit(0)), 1)),
    # pow := fun x y => x; pow 0 0 is 1
    "pow_forged": ("pow", ["add", "mul"], FIRST, keeps("IsZero", lambda x: N("pow", x, lit(0)), 0)),
    # shiftLeft := fun x y => x; shiftLeft 1 1 is 2
    "shiftLeft_forged": ("shiftLeft", ["add", "mul"], FIRST, keeps("IsOne", lambda x: N("shiftLeft", x, lit(1)), 1)),
    # beq := fun x y => true; beq 0 1 is false
    "beq_forged": ("beq", [], CONST_TRUE, always("IsTrue", lambda x: N("beq", x, lit(1)), lit(0))),
    # ble := fun x y => true; ble 1 0 is false
    "ble_forged": ("ble", [], CONST_TRUE, always("IsTrue", lambda x: N("ble", x, lit(0)), lit(1))),
    # div := fun x y => x; div 1 2 is 0
    "div_forged": ("div", NEEDS["div"], FIRST, keeps("NonZero", lambda x: N("div", x, lit(2)), 1)),
    # mod := fun x y => x; mod 1 1 is 0
    "mod_forged": ("mod", NEEDS["mod"], FIRST, keeps("NonZero", lambda x: N("mod", x, lit(1)), 1)),
    # shiftRight := fun x y => x; shiftRight 1 1 is 0
    "shiftRight_forged": ("shiftRight", NEEDS["shiftRight"], FIRST, keeps("NonZero", lambda x: N("shiftRight", x, lit(1)), 1)),
    # beq with ble's body: wrong only at beq 0 (succ x)
    "beq_is_ble": ("beq", [], HONEST["ble"][1], always("IsTrue", lambda x: N("beq", ZERO, succ(x)), lit(0))),
    # ble with beq's body
    "ble_is_beq": ("ble", [], HONEST["beq"][1], always("IsFalse", lambda x: N("ble", ZERO, succ(x)), lit(0))),
}

out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "..", "tests", "adv")
for name, (o, before, body, (lty, lval, inst)) in BAD.items():
    w = prelude(o in BOOL_OPS)
    for b in before: op(w, b)
    op(w, o, body)
    contradiction(w, lty, lval, inst)
    w.save(f"{out}/bad_natdef_{name}.ndjson")

# div is as it should be, through a Nat.div.go that returns x: div x 2 = x
w = prelude(True)
for b in ("ble", "pred", "sub"): op(w, b)
w.defn("Nat.div.go", GO, lams([("y", NAT), ("hy", c("Top")), ("fuel", NAT), ("x", NAT), ("h", c("Top"))], v("x")))
op(w, "div")
contradiction(w, *keeps("NonZero", lambda x: N("div", x, lit(2)), 1))
w.save(f"{out}/bad_natdef_div_forged_go.ndjson")

# the helper counts nothing (modCore.go's body under div.go's name): the
# quotient is always 0. No lemma over a variable shows it by reduction, so
# the file has no contradiction in it; a kernel that trusts the definition
# accepts it and computes 4 / 2 = 2 where the definition gives 0.
w = prelude(True)
for b in ("ble", "pred", "sub"): op(w, b)
w.defn("Nat.div.go", GO, go_body(lambda x: ZERO, lambda r: r))
op(w, "div")
w.save(f"{out}/bad_natdef_div_go_no_count.ndjson")

# mod is as it should be, through a Nat.modCore.go that returns x:
# mod (succ x) 1 = succ x
w = prelude(True)
for b in ("ble", "pred", "sub"): op(w, b)
w.defn("Nat.modCore.go", GO, lams([("y", NAT), ("hy", c("Top")), ("fuel", NAT), ("x", NAT), ("h", c("Top"))], v("x")))
op(w, "modCore"); op(w, "mod")
contradiction(w, *always("NonZero", lambda x: N("mod", succ(x), lit(1)), lit(0)))
w.save(f"{out}/bad_natdef_mod_forged_go.ndjson")

# mod without the case of a zero divisor: mod (succ x) 0 = 0 where the
# native arithmetic has succ x (modCore's test of 1 ≤ y dropped, and the
# helper stops at fuel 0 with 0)
w = prelude(True)
for b in ("ble", "pred", "sub", "modCore.go"): op(w, b)
w.defn("Nat.modCore", NNN, XY(go_call("Nat.modCore.go", succ(v("x")), v("x"))))
op(w, "mod")
w.save(f"{out}/bad_natdef_mod_no_zero_divisor.ndjson")

# div with no helper declared (the recursion written out in its own body)
w = prelude(True)
for b in ("ble", "pred", "sub"): op(w, b)
w.defn("Nat.quot.go", *HONEST["div.go"])
op(w, "div", XY(brec(NAT, ZERO, go_call("Nat.quot.go", succ(v("x")), v("x")), app(c("Nat.ble"), succ(ZERO), v("y")))))
w.save(f"{out}/bad_natdef_div_no_go.ndjson")

# sub's body is honest about a Nat.pred that is the identity: sub x 1 = x
w = prelude(False)
op(w, "pred", lam("x", NAT, v("x"))); op(w, "sub")
contradiction(w, *keeps("NonZero", lambda x: N("sub", x, lit(1)), 1))
w.save(f"{out}/bad_natdef_sub_forged_pred.ndjson")

# mul's body is honest about a Nat.add.{u} that is no built-in (it has a
# universe parameter) and returns its first argument: mul x 1 = 0
w = prelude(False)
w.defn("Nat.add", NNN, FIRST, lp=("u",))
op(w, "mul", XY(nrec(NAT, ZERO, lambda n, ih: app(c("Nat.add", 0), ih, v("x")), v("y"))))
contradiction(w, *always("IsZero", lambda x: N("mul", x, lit(1)), lit(1)))
w.save(f"{out}/bad_natdef_mul_levelled_add.ndjson")

# mul's body is honest, through a copy of add: but Nat.add, which its
# equations are stated with, comes after it. No contradiction follows (the
# file is consistent); the rule is that the operation is declared first.
w = prelude(False)
w.defn("Nat.plus", *HONEST["add"])
op(w, "mul", XY(nrec(NAT, ZERO, lambda n, ih: app(c("Nat.plus"), ih, v("x")), v("y"))))
op(w, "add")
w.save(f"{out}/bad_natdef_mul_before_add.ndjson")

# sub without any Nat.pred (its body has its own copy)
w = prelude(False)
w.defn("Nat.before", *HONEST["pred"])
op(w, "sub", XY(nrec(NAT, v("x"), lambda n, ih: app(c("Nat.before"), ih), v("y"))))
w.save(f"{out}/bad_natdef_sub_no_pred.ndjson")


def uses(w, name, pred, term):
    """A theorem that holds only by computing `term`."""
    w.thm(name, app(c(pred), term), c("top"))


def open_eq(w, name, lhs, rhs):
    """∀ (P : Nat → Prop) (x y : Nat), P lhs → P rhs by the identity: holds
    only by unfolding the definition under variables."""
    bs = [("P", pi("n", NAT, PROP)), ("x", NAT), ("y", NAT)]
    w.thm(name, pis(bs + [("h", app(v("P"), lhs))], app(v("P"), rhs)), lams(bs + [("h", app(v("P"), lhs))], v("h")))


GOOD = {
    "add": lambda w: (uses(w, "native", "IsOne", N("add", lit(0), lit(1))),
                      open_eq(w, "step", N("add", v("x"), succ(v("y"))), succ(N("add", v("x"), v("y"))))),
    "sub": lambda w: (uses(w, "native", "IsOne", N("sub", lit(5), lit(4))), uses(w, "floor", "IsZero", N("sub", lit(3), lit(7))),
                      open_eq(w, "step", N("sub", v("x"), succ(v("y"))), app(c("Nat.pred"), N("sub", v("x"), v("y"))))),
    "mul": lambda w: (uses(w, "native", "NonZero", N("mul", lit(3), lit(4))),
                      uses(w, "zero", "IsZero", N("mul", lit(3), lit(0))),
                      open_eq(w, "step", N("mul", v("x"), succ(v("y"))), N("add", N("mul", v("x"), v("y")), v("x")))),
    "pow": lambda w: (uses(w, "native", "IsOne", N("pow", lit(7), lit(0))), uses(w, "zero", "IsZero", N("pow", lit(0), lit(3))),
                      open_eq(w, "step", N("pow", v("x"), succ(v("y"))), N("mul", N("pow", v("x"), v("y")), v("x")))),
    "shiftLeft": lambda w: (uses(w, "native", "IsOne", N("shiftLeft", lit(1), lit(0))), uses(w, "zero", "IsZero", N("shiftLeft", lit(0), lit(9))),
                            open_eq(w, "step", N("shiftLeft", v("x"), succ(v("y"))), N("shiftLeft", N("mul", lit(2), v("x")), v("y")))),
    "div": lambda w: (uses(w, "native", "IsOne", N("div", lit(7), lit(4))), uses(w, "zero", "IsZero", N("div", lit(7), lit(0))),
                      uses(w, "exact", "IsOne", N("sub", N("div", lit(100), lit(7)), lit(13)))),
    "mod": lambda w: (uses(w, "native", "IsOne", N("mod", lit(7), lit(3))), uses(w, "zero", "IsOne", N("mod", lit(1), lit(0))),
                      uses(w, "small", "IsOne", N("mod", lit(1), lit(5))), uses(w, "exact", "IsZero", N("mod", lit(91), lit(7)))),
    "shiftRight": lambda w: (uses(w, "native", "IsOne", N("shiftRight", lit(5), lit(2))), uses(w, "zero", "IsZero", N("shiftRight", lit(5), lit(3))),
                             open_eq(w, "step", N("shiftRight", v("x"), succ(v("y"))), N("div", N("shiftRight", v("x"), v("y")), lit(2)))),
    "beq": lambda w: (uses(w, "native", "IsTrue", N("beq", lit(6), lit(6))), uses(w, "differ", "IsFalse", N("beq", lit(6), lit(7)))),
    "ble": lambda w: (uses(w, "native", "IsTrue", N("ble", lit(6), lit(7))), uses(w, "above", "IsFalse", N("ble", lit(7), lit(6)))),
}
for o, probes in GOOD.items():
    w = prelude(o in BOOL_OPS)
    for b in NEEDS[o]: op(w, b)
    op(w, o)
    probes(w)
    w.save(f"{out}/good_natdef_{o}.ndjson")

# every checked operation in one file, each used natively after the others
w = prelude(True)
for o in ("add", "pred", "sub", "mul", "pow", "shiftLeft", "beq", "ble", "div.go", "div", "modCore.go", "modCore", "mod", "shiftRight"): op(w, o)
uses(w, "all", "IsOne", N("sub", N("shiftLeft", N("pow", lit(2), lit(3)), N("mul", lit(1), lit(2))), N("add", lit(30), lit(1))))
uses(w, "decide", "IsTrue", N("beq", N("mul", lit(6), lit(7)), lit(42)))
uses(w, "order", "IsTrue", N("ble", N("pow", lit(2), lit(10)), lit(1024)))
uses(w, "divide", "IsOne", N("mod", N("div", N("shiftRight", lit(1000), lit(3)), lit(4)), lit(6)))
w.save(f"{out}/good_natdef_all.ndjson")

# Vectors of an earlier suite whose subject is the native arithmetic on wide
# literals, not the definitions: they defined every operation as `fun a b =>
# a`, which the check now rejects. Written again here with honest add, mul,
# shiftLeft and (through div) shiftRight. land is not checked (README), and
# stays a placeholder; so does a shiftRight with a universe parameter, which
# is no built-in at all and unfolds to its body.
def wide_mask(name, levelled, k):
    w = prelude(True)
    for o in ("add", "mul", "shiftLeft") + (() if levelled else ("ble", "pred", "sub", "div.go", "div", "shiftRight")): op(w, o)
    if levelled: w.defn("Nat.shiftRight", NNN, FIRST, lp=("u",))
    w.defn("Nat.land", NNN, FIRST)
    shr = c("Nat.shiftRight", 0) if levelled else c("Nat.shiftRight")
    low = N("shiftLeft", lit(5), lit(8388685))
    goal = N("add", low, N("land", app(shr, N("shiftLeft", lit(7), lit(8388750)), lit(65)), low))
    bs = [("P", pi("n", NAT, PROP)), ("h", app(v("P"), N("shiftLeft", lit(k), lit(8388685))))]
    w.thm("wideMask", pis(bs, app(v("P"), goal)), lams(bs, v("h")))
    w.save(f"{out}/{name}.ndjson")


wide_mask("good_nat_large_land_shift_31", False, 10)
wide_mask("bad_nat_large_land_shift_31", False, 5)
wide_mask("good_nat_large_land_shift_levelled_31", True, 5)
wide_mask("bad_nat_large_land_shift_levelled_31", True, 10)


# The same for the vectors of a shiftRight with a universe parameter under
# land and mod (it unfolds to its body, 5; the native shift would give 2):
# mod is honest here, land a placeholder.
def bits(name, with_mod, pred):
    w = prelude(True)
    for o in NEEDS["mod"] + ["mod"]: op(w, o)
    w.defn("Nat.land", NNN, FIRST)
    w.defn("Nat.shiftRight", NNN, FIRST, lp=("u",))
    shifted = app(c("Nat.shiftRight", 0), lit(5), lit(1))
    uses(w, "t", pred, N("mod", shifted, lit(2)) if with_mod else N("land", shifted, lit(1)))
    w.save(f"{out}/{name}.ndjson")


bits("good_nat_bits_levelled_31", False, "IsOne")
bits("bad_nat_bits_levelled_31", False, "IsZero")
bits("good_nat_bits_mod_levelled_31", True, "IsOne")
bits("bad_nat_bits_mod_levelled_31", True, "IsZero")
print("natdef vectors written")
