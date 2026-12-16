# Contributing

PRs are welcome, from people and from agents. A few things that will save us both time.

## Soundness first

Gruszka is a kernel. A faster kernel that accepts one wrong proof is worse than no kernel.

- Run `scripts/gates_all.sh` before you open a PR. It covers the small tests, the adversarial vectors, `--only`, the poisoned corpora and parity.
- If you change what the kernel accepts or how it reduces, add adversarial files to `tests/adv/`: a `good_` one that must pass and a `bad_` one that must be rejected. The best ones are built from the exact trick your change could get wrong.
- If you are not sure whether Lean accepts something, check it against Lean's kernel and say so in the PR.

## How I judge performance changes

I go by **wall time, cycles and peak RAM**. Instruction counts are nice to look at, but they don't decide anything. Gruszka spends most of its time waiting on memory, so a change that drops instructions but adds memory traffic or lowers IPC usually ends up slower, not faster.

- Measure on the whole basket, not one file: CFSG (or its slow slices), FLT, RH, GRH and Mathlib. They are in the [jasisz/susz](https://huggingface.co/datasets/jasisz/susz) dataset. A change that only helps a microbenchmark is a hard sell.
- Use the PGO build (`scripts/build-pgo.sh init.susz`), since that's what the README numbers and the Arena use.
- Do alternating pairs (A B A B …) on an otherwise quiet machine and report medians. Show wall, cycles and peak RAM in the table.
- More RAM for the same speed is a loss. More code for no measurable gain is a loss too.
- Thresholds have to tune themselves. No constants picked to make one corpus look good.

**If a change wins on some corpora and loses on others, it comes down to my gut feeling.** Seriously. I'll look at which corpora move, by how much, and how much code it costs, and then I'll just decide. Sorry in advance.

## Small PRs

One idea per PR, with its own numbers. A neutral part riding along with a winning part will probably be asked to leave.
