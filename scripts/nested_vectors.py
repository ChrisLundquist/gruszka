"""Run with python3 scripts/nested_vectors.py and Lean 4.38.0-rc1 on PATH;
the argument `proof`, with Lean 4.36.0 on PATH, makes the ind_proof_let pair.

Use the kernel's own counts, motives, minor premises and rules. In this
exporter --export-mdata keeps nondep, but Expr.eqv still shares nodes up
to binder names/info. Split only the affected constructor path. The old
annotation in the recursors is intentional: replay compares by Expr.eqv.
"""
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

TESTS = Path(__file__).resolve().parents[1] / "tests"


class Block:
    def __init__(self, src, count):
        self.rows = [json.loads(line) for line in src.splitlines()]
        self.block = self.rows.pop()["inductive"]
        assert {t["numNested"] for t in self.block["types"]} == {count}
        self.exprs = {r["ie"]: r for r in self.rows if "ie" in r}

    def add(self, **fields):
        i = len(self.exprs)
        assert i not in self.exprs
        self.exprs[i] = dict(fields, ie=i)
        self.rows.append(self.exprs[i])
        return i

    def name(self, label):
        n = max(r.get("in", 0) for r in self.rows) + 1
        self.rows.append({"in": n, "str": {"pre": 0, "str": label}})
        return n

    def param(self, ctor):
        ty = self.exprs[ctor["type"]]["forallE"]
        return self.exprs[ty["type"]]["app"]["arg"]

    def change(self, ctor_idx, tag, **fields):
        ctor = self.block["ctors"][ctor_idx]
        arg = self.param(ctor)
        if tag == "mdata":
            new = self.add(mdata={"expr": arg, "data": {}})
        else:
            new = self.add(**{tag: {**self.exprs[arg][tag], **fields}})
        ty = self.exprs[ctor["type"]]["forallE"]
        app = self.add(app={**self.exprs[ty["type"]]["app"], "arg": new})
        ctor["type"] = self.add(forallE={**ty, "type": app})

    def rec_only(self, tag, **fields):
        # Change a nested parameter in just one recursor, leaving every
        # constructor and the types shared by the remaining recursors alone.
        old = self.param(self.block["ctors"][0])
        new = self.add(**{tag: {**self.exprs[old][tag], **fields}})
        memo = {old: new}

        def replace(i):
            if i not in memo:
                row = self.exprs[i]
                memo[i] = i
                for key, refs in (("app", ("fn", "arg")), ("forallE", ("type", "body"))):
                    if key in row:
                        obj = row[key]
                        edited = {**obj, **{r: replace(obj[r]) for r in refs}}
                        if edited != obj:
                            memo[i] = self.add(**{key: edited})
            return memo[i]

        rec = self.block["recs"][0]
        ty = replace(rec["type"])
        assert ty != rec["type"]
        rec["type"] = ty

    def save(self, case):
        path = TESTS / "adv" / f"{case}.ndjson"
        data = self.rows + [{"inductive": self.block}]
        path.write_text("".join(json.dumps(r, separators=(",", ":"), sort_keys=True) + "\n"
                                for r in data))

    def pair(self, label):
        self.save("good_nested_" + label)
        bad = deepcopy(self)
        bad.block["types"][-1]["numNested"] ^= 1
        bad.save("bad_nested_" + label + "_count")
        bad = deepcopy(self)
        bad.block["recs"][-1]["numMotives"] += 1
        bad.save("bad_nested_" + label + "_rec")


def generate(work):
    shutil.copyfile(TESTS / "adv-base" / "NestedExact.lean", work / "NestedExact.lean")
    subprocess.run(["lean", "-o", "NestedExact.olean", "NestedExact.lean"], cwd=work, check=True)
    lib = subprocess.check_output(["lean", "--print-libdir"], text=True).strip()

    def export(name, count):
        data = subprocess.check_output(
            ["leanexport", "NestedExact", "--", name, "--export-mdata"], cwd=work,
            env=dict(os.environ, LEAN_PATH=os.pathsep.join([".", lib])), text=True)
        return Block(data, count)

    binder = export("BinderNest", 2)
    binder.change(1, "forallE", binderInfo="implicit")
    binder.pair("binder")
    binder.rec_only("forallE", name=0, binderInfo="instImplicit")
    binder.save("good_nested_replay_binder")

    let = export("LetNest", 2)
    let.pair("let")
    let.rec_only("letE", nondep=True)
    let.save("bad_nested_replay_nondep")

    named = export("NameNest", 2)
    named.change(1, "forallE", name=named.name("y"))
    named.save("good_nested_binder_name")

    mutual = export("MutualNest", 2)
    assert len(mutual.block["types"]) == 2
    mutual.change(2, "forallE", binderInfo="implicit")
    mutual.pair("mutual")

    md = export("MdNest", 1)
    wrapped = deepcopy(md)
    wrapped.change(1, "mdata")
    wrapped.pair("mdata")

    # A duplicate name id with the same spelling must still merge.
    md.change(1, "forallE", name=md.name("x"))
    md.save("good_nested_shared")
    for label, fields in [("binder", {"binderInfo": "implicit"}), ("name", {"name": 0})]:
        bad = deepcopy(md)
        bad.change(1, "forallE", **fields)
        bad.save(f"bad_nested_merged_{label}")

    same = export("SameLet", 1)
    same.save("good_nested_shared_let")
    # Keep one auxiliary type and all constructor types unchanged. The
    # only difference in the replayed recursor is a single let field.
    for case, fields in [("bad_nested_replay_let", {"nondep": True}),
                         ("good_nested_replay_let_name", {"name": 0})]:
        replay = deepcopy(same)
        replay.rec_only("letE", **fields)
        replay.save(case)
    for label, fields in [("let", {"nondep": True}), ("let_name", {"name": 0})]:
        bad = deepcopy(same)
        bad.change(1, "letE", **fields)
        bad.save(f"bad_nested_merged_{label}")


def generate_proof(work):
    shutil.copyfile(TESTS / "adv-base" / "ProofLet.lean", work / "ProofLet.lean")
    subprocess.run(["lean", "-o", "ProofLet.olean", "ProofLet.lean"], cwd=work, check=True)
    lib = subprocess.check_output(["lean", "--print-libdir"], text=True).strip()
    data = subprocess.check_output(
        ["leanexport", "ProofLet", "--", "ProofLet", "--export-mdata"], cwd=work,
        env=dict(os.environ, LEAN_PATH=os.pathsep.join([".", lib])), text=True)
    rows = [json.loads(line) for line in data.splitlines()]
    # The last nondep let is the recursor's copy of the one in the proof.
    lets = [r["letE"] for r in rows if "letE" in r and r["letE"]["nondep"]]
    assert len(lets) == 2
    for case, nondep in (("good_ind_proof_let", True), ("bad_ind_proof_let", False)):
        lets[-1]["nondep"] = nondep
        (TESTS / "adv" / f"{case}.ndjson").write_text(
            "".join(json.dumps(r, separators=(",", ":"), sort_keys=True) + "\n" for r in rows))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        (generate_proof if sys.argv[1:] == ["proof"] else generate)(Path(work))
