# Biochemical systems

Each folder is a complete Lean project. Open one folder and follow its README to build and audit the proof.

- [sAIF resources](saif-resources/) bounds the resources a feedback loop uses when the load can arrive at any time.
- [sAIF binding](saif-binding/) compares how much binding the free output can tolerate during the response and at equilibrium.
- [Missing bit](missing-bit/) compares a fixed schedule with feedback from the metabolite level.
- [One bit](one-bit/) asks how late and how noisy a single reading can be.
- [Palmitate](palmitate/) compares a fixed concentration with a finite donor supply.

## How the models relate

The sAIF notebooks use the same five-state equations. The resources
notebook fixes the new binding capacity at 2 and varies the switch time.
The binding notebook varies both capacity and switch time. Each project
has its own `SAIF` library, so build it from its own folder.

One bit builds on the Missing bit model. It includes a copy of the
[model and proofs](one-bit/MissingBit/), the library entry point
`MissingBit.lean`, the earlier notebook and its checks. This lets you build
either project on its own and reproduce the results of each edition.
The [new notebook](one-bit/OneBitNotebook.lean) uses [OneBit](one-bit/OneBit/)
and [OneBitLimits](one-bit/OneBitLimits/) for the single-reading results.
Only the [original notebook](missing-bit/MissingBitNotebook.lean) has a saved
Missing bit record in the gallery.
