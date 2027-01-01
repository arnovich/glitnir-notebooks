# Biochemical systems

Each folder is a complete Lean project. Open one folder and follow its README to build and audit the proof.

- [sAIF resources](saif-resources/) bounds the resources a feedback loop uses when the load can arrive at any time.
- [sAIF binding](saif-binding/) compares how much binding the free output can tolerate during the response and at equilibrium.
- [sAIF population](saif-population/) compares two groups with the same reporter mean and variance but different fractions of free outputs in range.
- [Overshoot](the-overshoot/) proves that a feedback loop cannot make up a shortage without passing its target.
- [Missing bit](missing-bit/) compares a fixed schedule with feedback from the metabolite level.
- [One bit](one-bit/) asks how late and how noisy a single reading can be.
- [Palmitate](palmitate/) compares a fixed concentration with a finite donor supply.
- [Lipid turnover](lipid-turnover/) asks whether the timing of lipid inputs can account for a difference between two reported signal profiles.

## How the models relate

The sAIF notebooks use the same five-state equations. The resources
notebook fixes the new binding capacity at 2 and varies the switch time.
The binding notebook varies both capacity and switch time. The population
notebook fixes the capacity at 2 and compares members whose switch times
differ. Each of these projects
has its own `SAIF` library, so build it from its own folder.

The overshoot project uses a simpler loop, in which the controller species are
lost only by removing each other. Its proof covers every choice of positive rates.

One bit builds on the Missing bit model. It includes a copy of the
[model and proofs](one-bit/MissingBit/), the library entry point
`MissingBit.lean`, the earlier notebook and its checks. This lets you build
either project on its own and reproduce the results of each edition.
The [new notebook](one-bit/OneBitNotebook.lean) uses [OneBit](one-bit/OneBit/)
and [OneBitLimits](one-bit/OneBitLimits/) for the single-reading results.
Only the [original notebook](missing-bit/MissingBitNotebook.lean) has a saved
Missing bit record in the gallery.

The lipid turnover notebook uses reported signals from Figure 3B of
[van den Berg et al.](https://doi.org/10.1002/1873-3468.15092). It studies a
two-class balance model. The palmitate notebook studies donor supply
in a separate model from the same paper.
