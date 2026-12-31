# What phospholipid production reveals about acyl supply

Start with [PalmitateNotebook.lean](PalmitateNotebook.lean). It gives the mathematical comparison, derivation and thirteen checked statements in the namespace `Palmitate.Notebook`. [The model specification](model.md) explains the equations, units and event.

The question concerns two mathematical alternatives after an identical 8,000-second history. Both turn off ACC_FabD at the switch. One holds free palmitoyl-CoA at 5 µM. The other starts at 5 µM, tracks free donor as it binds and dissociates, and can receive additions. The original model deliberately fixes the abundant donor. It retains the ACC_FabD rate law with multiplier 1 after the switch.

## Reading the result

Let G be the actual gross phospholipid production over the next 600 seconds with donor held fixed. Let F(T) be gross production over any finite post-switch interval [0,T] under the alternative. Both integrate all 16 PA-to-PL conversion rates. The model output called “PL flux” measures removal. Its concentration equivalent is the sum of those removal rates divided by the fixed one-litre volume.

* **Fixed donor.** G ≥ 796.69 µM. Net 16-CoA binding exceeds 1,560 µM. A fixed concentration permits cumulative use many times the pool size.
* **No additions.** F(T) + 400 µM < G for every T ≥ 0. Sharing the same starting precursor pools is essential to this estimate.
* **Replenishment.** B(t) is cumulative additional supply and d(t) is free donor remaining at time t. With an opening 5 µM the necessary conditions below are in µM. Fractions refer to G itself.

| Target | Necessary net use by T | Necessary additions by T |
|---|---:|---:|
| F(T) ≥ 0.9 G | ≥ 591.93599 | B(T) ≥ 586.93599 + d(T) |
| F(T) ≥ G | ≥ 827.03999 | B(T) ≥ 822.03999 + d(T) |

For a 600-second alternative reaching 90%, B(575) ≥ 71.93599 + d(575). No additions through second 575 inclusive therefore rule out that target even with arbitrarily large later supply. A terminal jump can increase B and d together without increasing production. None of the bounds gives a sufficient amount or a latest sufficient arrival time.

All decimals in the theorems are exact. Their digits describe inequalities in this model, with no claim of experimental precision. Net binding includes donor still bound to enzymes. The mathematical interventions establish no measured effect in cells.

## Replay

Install Elan and use a fresh extraction. From the directory containing `lakefile.toml`, run the following commands. Lean 4.36.0 and all package revisions, including Mathlib v4.36.0, are pinned. The first run needs access to the public dependencies unless they are already cached. No external model file is needed to check the proofs.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh Checks -v
```

The build checks the notebook and [boundary cases](Checks.lean). The [separate diagnostic](Audit.lean) prints the transitive axioms of every notebook statement and checks all constants in the local modules, allowing only `propext`, `Classical.choice` and `Quot.sound`. The last command adds a fresh replay with Lean’s kernel of the built modules reachable from `Checks` and may take considerably longer. The notebook imports local modules and should be opened inside this project.

## Proof map

1. [Model](Bridge/Model.lean), [upstream](Bridge/Upstream.lean), [columns](Bridge/Columns.lean) and [trace](Bridge/Trace.lean) define the field, its linear observables, initial conditions and two phases. [Existence](Bridge/Existence.lean) supplies the nonnegative solution argument.
2. [Pre-switch bounds](Bridge/Close.lean), [precursor cap](Bridge/Finite.lean) and [the transient comparison](Bridge/Transient.lean) carry the specified starting state to the fixed-donor production bound. [Throughput](Bridge/Through.lean) also bounds net donor binding.
3. [Acyl accounting](Bridge/Cost.lean), [the shared PA comparison](Bridge/FiniteContrast.lean) and [the output fraction](Budget/SupplyReader.lean) establish the finite-reserve contrast.
4. [Cumulative inputs](Budget/Inlet.lean), [positivity](Budget/Positive.lean), [well-posedness](Budget/Unique.lean) and [the zero-input reduction](Budget/Reduction.lean) cover general monotone additions. [Examples](Budget/Plans.lean) include sums of jumps and integrals of rates.
5. [Net binding](Budget/Accounting.lean), [the alternative inventory](Budget/Ledger.lean), [reference precursor credit](Budget/Credit.lean) and [transfer capacity](Budget/Capacity.lean) give the amount and timing inequalities. [Timing](Budget/Timing.lean) handles changes confined to a single terminal instant.

## Source and attribution

Stefan Pieter Hendrik van den Berg, Adja Zoumaro-Djayoon, Flora Yang and Gregory Bokinsky describe the biological model in [FEBS Letters 599 (2025), 667–681](https://doi.org/10.1002/1873-3468.15092). See Figure 4, Table S1 for starting concentrations and Table S2 for reaction parameters. The paper credits Gregory Bokinsky with constructing the COPASI model. Gregory Bokinsky and Stefan van den Berg provide [*Data and COPASI codes for van den Berg et al., 2024*, Figshare v1 (2025)](https://doi.org/10.6084/m9.figshare.27302661.v1), [file 49994505](https://ndownloader.figshare.com/files/49994505). Archived deposit metadata lists [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The real-valued equations here reconstruct the model. The post-switch shutdown, finite and replenished donor alternatives and mathematical proofs are new analyses. No original data, figures or model file are included.

For an optional check of the source equations, download the cited file separately and use Python 3.9 or later with the standard library. The checker also accepts a gzip-compressed copy.

```sh
python3 -I -B -OO check_deposit.py FAS_20241010_Simplify_v1.2_palmitate_3.cps
```

The uncompressed SHA-256 is `9f4c31be699e5dcf526e15d38f9293a6b55c3c6af99ce980291fe8e90fffe423`. This check compares the XML with expected equations and parameters. Correspondence between those equations and the Lean definitions requires inspection. The proofs concern continuous real equations, independently of numerical integration and empirical adequacy.
