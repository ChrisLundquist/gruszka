#!/usr/bin/env python3
"""alone.py FILE NAME: a file of run.sh with only one of the generated
declarations, NAME (t.12, X12.T0), for gruszka or leanchecker --from-export."""
import json, re, sys

names = {0: ""}
for line in open(sys.argv[1]):
    o = json.loads(line)
    if "in" in o:
        k = o.get("str") or o["num"]
        names[o["in"]] = (names[k["pre"]] + "." if k["pre"] else "") + str(k.get("str", k.get("i")))
    d = o.get("thm") or (o["inductive"]["types"][0] if "inductive" in o else None)
    if not d or names[d["name"]] == sys.argv[2] or not re.match(r"[tf]\.\d|X\d", names[d["name"]]):
        sys.stdout.write(line)
