# The initial value problem

The reference is Gregory Bokinsky and Stefan van den Berg, [Figshare 27302661, version 1](https://doi.org/10.6084/m9.figshare.27302661.v1), file [49994505](https://ndownloader.figshare.com/files/49994505), associated with the [FEBS Letters article](https://doi.org/10.1002/1873-3468.15092). The equations below use micromolar concentrations, seconds and continuous deterministic dynamics. All displayed model decimals are treated as exact reals. The [static audit](check_deposit.py) checks the source independently of the [Lean definitions](Bridge/Model.lean). Neither step validates a floating-point time-course implementation.

## Coordinates and units

The 69 reaction species have the following roles.

| Coordinates | Count | Lean indices |
|---|---:|---|
| FabH, FabB, free ACP and malonyl-ACP | 4 | `fabH fabB acp mal` |
| Saturated acyl-ACP of even lengths 4 through 18 | 8 | `a4` through `a18` |
| Unsaturated acyl-ACP of even lengths 10 through 20 | 6 | `u10` through `u20` |
| Free PlsB and PlsC | 2 | `freeB freeC` |
| Bound PlsB and PlsC complexes | 6 + 7 | `b i`, `c i` |
| LPA | 4 | `lpa i` |
| PA and PL | 16 + 16 | `pa k`, `pl k` |

For each lipid the first-chain order is 16:0, 16:1, 18:0, 18:1. The second-chain order is 16:0, 16:1, 18:1, 20:1. Indices are zero based. A pair with row i and column j has index k = 4i+j. The inactive 10u-ACP coordinate stays zero. The two reactions at the branch both use **10-ACP** despite the name `10uFabB` on one of them.

There are five fixed species. They are acetyl-CoA, CdsA, 16-CoA, 16u-CoA and 18u-CoA. They can enter rates even though reactions do not change their concentrations. The event sets 16-CoA. Both unsaturated acyl-CoA concentrations stay zero. Assigned quantities are evaluated from the state. Composition ratios that are undefined at an empty initial pool do not enter the differential equations.

For the single fixed litre, dividing particle counts by **602214075999999990** gives µM, using the printed Avogadro value and 10⁻⁶ mol per µmol. The nonzero starting concentrations below are reduced fractions. All other reaction and fixed species start at zero.

| Species | Exact initial concentration |
|---|---:|
| FabH | 32118084053333329 / 20073802533333333 |
| FabB | 301107038000000000 / 60221407599999999 |
| ACP | 3011070380000000000 / 60221407599999999 |
| PlsB | 3011070380000000 / 6691267511111111 |
| PlsC | 8010500342577362 / 20073802533333333 |
| Acetyl-CoA | 36132844559999998000 / 60221407599999999 |
| CdsA | 1338253502222222 / 6691267511111111 |

The stored 15,000 s task uses a 5 s output spacing, first output at 7,990 s and no steady-state initialization. At time ≥ 8,000 s the single trigger first becomes true. With no delay it assigns 5 to 16-CoA. In [Run](Bridge/Trace.lean) the first phase has fixed concentration d = 0 for 8,000 s. The second phase starts at the same dynamic state with d = 5, and covers the next 600 s. This assignment changes binding rates at once. The dynamic PL, PA and LPA states have no jump. The two phase derivatives at their common endpoint are one-sided. See COPASI on [species](https://copasi.org/Support/User_Manual/The_Model_in_COPASI/Species/), [deterministic scaling](https://copasi.org/Support/User_Manual/The_Model_in_COPASI/Deterministic_Interpretation_of_the_Model/) and [event assignments](https://github.com/copasi/COPASI/blob/Build-272/copasi/math/CMathEvent.cpp#L80-L127).

## The 93 reaction columns

Each column contributes its rate times its net change in reaction species. The [column definition](Bridge/Columns.lean) uses weights, so choosing the weight of a single species returns its coordinate derivative. The sum of any linear observable's derivatives agrees with the weighted column sum. Below, brackets indicate concentration, and u in a chain name means unsaturated.

### 14 upstream columns

Write

\[
f(V,A,B,K_a,K_b)=\frac{VAB}{K_aK_b+AK_b+BK_a+AB}.
\]

Let Y be acetyl-CoA, M malonyl-ACP and N the sum of **free** acyl-ACP at 16, 16u, 18, 18u and 20u. The [upstream equations](Bridge/Upstream.lean) are as follows.

1. ACC_FabD changes free ACP into M at rate \(f(100,Y,[\mathrm{ACP}],500,10)(K/(K+N))^n\), with K = 4.9770300000000001 and n = 1.0046200000000001. These active-set entries and the shorter local reaction entries agree in binary64. The active decimals determine the real equations. In the mathematical perturbations the post-event rate is multiplied by γ.
2. FabH changes M into 4-ACP at rate \(f(5[\mathrm{FabH}],Y,M,10,2)\).
3. The [paper's description of Fig. 4](https://febs.onlinelibrary.wiley.com/doi/full/10.1002/1873-3468.15092) states that the elongation route labeled FabB combines FabB and FabF substrate preferences. Each of the 12 FabB columns converts one acyl-ACP plus one M into the next acyl-ACP plus free ACP. For incoming chain i the rate is \(f(10[\mathrm{FabB}]s,[i],M,2.5,2.5)\). Each arrow in the table takes the factor in the matching position. FabH and FabB concentrations have zero net derivative.

| Acyl-ACP chain sequence | Factors s |
|---|---|
| 4 → 6 → 8 → 10 → 12 → 14 → 16 → 18 | 0.33, 0.86, 0.97, 0.97, 1, 0.3, 0.02 |
| 10 → 12u → 14u → 16u → 18u → 20u | 0.97 × 2.500870818826594, 1, 0.3, 0.15, 0.01 |

### 79 downstream columns

The [downstream definition](Bridge/Model.lean) specifies a donor and the resulting lipid chain for each enzyme complex.

| Enzyme | Donor order | Association constants in that order (µM⁻¹ s⁻¹) |
|---|---|---|
| PlsB | 16-ACP, 16u-ACP, 18-ACP, 18u-ACP, 16-CoA, 18u-CoA | 1000, 50, 1000, 1000, 1000, 1000 |
| PlsC | 16-ACP, 16u-ACP, 18u-ACP, 20u-ACP, 16-CoA, 16u-CoA, 18u-CoA | 0.05k, k, k, k, 0.05k, k, k |

Here k = 1004.6157902783951. The associated pseudo-first-order rates from 5 µM 16-CoA alone are 5000 and 251.153947569598775 s⁻¹.

* **13 reversible binding columns.** Net rate equals the association constant times the free enzyme and donor concentrations minus the dissociation constant of 100 s⁻¹ times the complex concentration. An ACP donor leaves the free acyl pool on binding and returns on dissociation. Lean splits each net rate into forward and reverse terms in the same column.
* **6 PlsB transfers.** Each occupied PlsB complex transfers at rate \(9.9712864142891426 K_B/(K_B+W)\) times its concentration, with \(K_B=1199.8342492832924\) µM. Here W is the sum of all 16 PL concentrations. It creates the corresponding LPA and releases the enzyme.
* **28 PlsC transfers.** Each of seven complexes can consume each of four LPA species. With substrate concentration l the transfer rate is \(10.053144842632417 l/(0.14927944095789961+l)\) times the complex concentration. The product is the PA at that LPA row and the supplied column. The enzyme is released. Transfers through either enzyme release free ACP exactly when the donor was an ACP complex.
* **16 PA conversions.** For PA concentration p the corresponding PL is formed at rate \(10[\mathrm{CdsA}]p/(10+p)\). No sum over other PA species enters the denominator.
* **16 removals.** Each PL concentration w has removal rate \(0.00059999999999999995 w\). The assignment `PL flux` sums their amount rates. Dividing by 1 L gives the concentration rate R with unchanged numerical value.

The model has no dynamical equation representing replenishment of a fixed species. In the [finite-reserve alternative](Bridge/Cost.lean) the new free d coordinate loses exactly the two net 16-CoA binding rates. A chain already loaded on an enzyme has already left the free reservoir.

## Mathematical changes after the switch

The [fixed reference](Bridge/Transient.lean) sets the ACC_FabD multiplier to zero only after the switch. The pre-switch equations and the fixed donor event are unchanged. The [alternative](Budget/Inlet.lean) uses that same post-switch multiplier and the same 69 concentrations at the switch. It replaces the fixed donor with the free coordinate d. At time zero this coordinate equals D. For cumulative additions B, the free balance is

    d(t) = D + B(t) − ∫₀ᵗ net16(d(s), x(s)) ds.

Here x is the vector of the 69 original concentrations. At free PlsB and PlsC concentrations e and f and palmitoyl-bound complex concentrations b and c the signed binding rate is

    net16(d, x) = 1000 d e + 1004.6157902783951 × 0.05 d f − 100 (b+c).

The vector x evolves by the same 93 columns with the stated multiplier and current d. Only d can jump. The [integral equation](Bridge/IntegralEquation.lean) uses the continuous coordinate d−B alongside x. The physical vector including d is nonnegative. The [donor identity](Budget/Accounting.lean) holds at each time in the closed interval. Monotonicity and B(0) = 0 are the only shape restrictions on B. The [step function](Budget/Plans.lean) counts each jump at its specified time. For a general monotone function the value at the time itself is used, without extra continuity assumptions.

## What the source check establishes

The [checker](check_deposit.py) verifies the pinned uncompressed digest, task and event settings, states, units, reaction stoichiometry, rate formulas and kinetic parameter sources. This includes all 93 columns, 342 kinetic call references, 175 active parameter links, five fixed ACC parameters, 18 fixed globals and 20 global assignments. It checks the four assigned metabolite sums relevant to these equations. It does not interpret unrelated reporters or produce a Lean theorem about XML. Comparison of those formulas, the coordinate ordering and the conventions here with the Lean definitions remains a human-auditable step.
