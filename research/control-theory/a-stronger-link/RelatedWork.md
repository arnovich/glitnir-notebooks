# Relation to earlier results

## The four-state model

[Yuan, Koch, Salamon and Tannor (2012), Sec. III, Eq. 13](https://arxiv.org/pdf/1004.4050)
give the resonant four-amplitude equations and the obstruction from two
successive decaying levels. Their relaxed control problem bounds the
amplitude of the middle drive and leaves the outer controls unbounded.
Here the middle coupling stays fixed during each experiment, and the two
outer drives have independent integral budgets. A constraint on the
*maximum* permitted middle amplitude would allow any weaker link and
would therefore change the monotonicity question.

## A matching formula that also occurs in the static model

[Wang, Zhang and Jiang (2022), Eq. 4 and Table I](https://arxiv.org/pdf/2202.06960)
give the optimum static conversion efficiency of two coupled modes
when the detunings can be chosen independently. The following
substitution reproduces the two-branch bound in our problem.

* Use total linewidths X = P + 2g and Y = S + 2g.
* Use external linewidths P and S and cooperativity R = 4K²/(XY).
* Multiply the optimal internal efficiency by PS/(XY).

[Pair/Peak.lean](Pair/Peak.lean) checks this formula directly by
optimizing the rational function over the two frequency offsets.
These are different models. In the pulse problem P and S are
integrated squared couplings, and the differential equations contain
no detunings. The off-diagonal strict gaps show exactly why the
coincidence of upper formulas cannot by itself establish the
dynamical optimum.

## Other control objectives

[Jirari and Pötz (2005)](https://journals.aps.org/pra/abstract/10.1103/PhysRevA.72.013409)
study optimal fields for dissipative multilevel systems using Lindblad
dynamics and numerical control. [Optimal Pulse Design for
Dissipative-Stimulated Raman Exact Passage (2023)](https://doi.org/10.3390/e25050790)
optimizes energy or time at prescribed admissible loss for a three-level
system. The present question asks for a supremum over all finite
windows under two separate costs, in the four-state real model with
two consecutive decays.

A targeted search of transfer, STIRAP, pulse-energy control and
transduction studies did not identify these precise dynamic inequalities
or the strong-coupling limit under independent caps. This search does
not establish priority. The claims here concern mathematical results
for the stated equations. No experimental validation is implied.
