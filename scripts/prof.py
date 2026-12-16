# Self and inclusive CPU shares across threads of a Samply profile saved
# with --unstable-presymbolicate. Usage: prof.py PROFILE.json.gz [N]
import collections
import sys

from samply_data import load


def summarize(stacks):
    selfc, incl = collections.Counter(), collections.Counter()
    for weight, _, chain in stacks:
        selfc[chain[0]] += weight
        # Recursive frames count only once per stack.
        for name in dict.fromkeys(chain):
            incl[name] += weight
    return selfc, incl


if __name__ == "__main__":
    unit, stacks = load(sys.argv[1])
    selfc, incl = summarize(stacks)
    tot = sum(selfc.values())
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 30
    print(unit, tot)
    for label, counts in [("self", selfc), ("inclusive", incl)]:
        print("==", label)
        for name, count in counts.most_common(n):
            short = name.replace("gruszka::", "").replace("<tc::Worker>::", "W::")[:110]
            print("%5.1f%%  %s" % (100 * count / tot, short))
