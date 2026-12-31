import Band
import Contrast
import Coupling
import Fast
import Rigidity
import Strip
import Tilt

/-! # When can a stronger middle link make transfer worse?

Consider two stable levels joined by two decaying levels. An experimenter
can prepare the source, choose the pump and readout pulses, and measure
the population reaching the receiver. Increasing the middle coupling
might seem unconditionally helpful. Separate pulse budgets change that
conclusion.

We use the real resonant dynamics of [Yuan, Koch, Salamon and Tannor,
Eq. 13](https://arxiv.org/pdf/1004.4050), with equal amplitude losses
$g>0$ and constant middle coupling $K$.

$$x'=-pa,\qquad a'=px-ga-Kb,\qquad b'=Ka-gb-sy,\qquad y'=sb.$$

The system starts at $(1,0,0,0)$. Both controls are continuous and may
change sign. Their integrals of squared amplitude over the experiment are
at most $P$ and $S$, respectively. Write $V(K)$ for the supremum of the
final $y^2$ over all such experiments of arbitrary finite duration.
Here a supremum makes no claim of finite-time attainment.
-/

namespace Chain.UnequalNotebook
open Filter Set Topology

variable {g K P S : ℝ}

/-! ## A finite counterexample

Fix $g=1$, $P=1/5$, $S=269/50$. Even the larger cap is below
$2\sqrt{g^2+K^2}$ at $K=5/2$. Despite complete freedom to redesign
both pulses and choose a new duration, the best possible output drops
by more than one ninth for **every** $K\ge25$ relative to $K=5/2$.
For all sufficiently large $K$ the loss exceeds one fifth.
-/

theorem drop :
    (∀ K ≥ 25, sSup (joint 1 K (1/5) (269/50)) <
      8/9*sSup (joint 1 (5/2) (1/5) (269/50))) ∧
    ∀ᶠ K in atTop, sSup (joint 1 K (1/5) (269/50)) <
      4/5*sSup (joint 1 (5/2) (1/5) (269/50)) := by
  refine ⟨fun K hk => beyond hk, ?_⟩
  have h := fast_limit (g := 1) (P := 1/5) (S := 269/50)
    (by norm_num) (by norm_num) (by norm_num)
  have value : fast_value 1 (1/5) (269/50) = 1/21 := by norm_num [fast_value]
  rw [value] at h
  exact h.eventually_lt_const (by linarith [slow_link])

/-! To prove the lower bound, cut a matched logistic pulse of nominal
fluence $1/4$ at progress $4/5$. Its readout costs at most $1/5$.
Integrating the pump bound adds at most
$[(29-1/16)/9]\log 5$. Exchange the two pulses by time reversal
and take the limit of finite preparations. This yields $V(5/2)>0.0602$.

For the converse put $q=25/K$. The comparison in
`Contrast/Comparison.lean` differentiates

$$(x-19/20)^2 + a^2 - (79/1000)qab + (1+q^2/400)(b^2+y^2).$$

Every prefix of an admissible experiment obeys $4/5\le x\le1$ and
$y^2\le1/15$. On this part of the state ball the derivative is bounded
above by $(6/25)p^2+(11/20000)s^2$. The resulting upper bound is
$0.05346$ for all $K\ge25$ and $4/75$ for $K=25$. As $K\to\infty$ the
optimum tends to $1/21$ by the last section below, and $1/21$ is less
than $\tfrac45\cdot0.0602$.

The full optimum over nonnegative couplings is achieved at some finite
$1<K<25$. This is an existence statement about the coupling, while the
pulse value for that coupling remains a supremum. -/

/-! ## An upper bound with a familiar shape

Let $U=(P+2g)(S+2g)$ and $R=4K^2/U$. The simple ceiling $C=PS/U$
holds for every coupling. For positive caps below $2\sqrt{g^2+K^2}$
the earlier integral estimate gives the stronger bound

$$V(K)\le C\begin{cases}
  4R/(1+R)^2 & R\le1,\\
  1 & R>1.
\end{cases}$$

This formula is also the peak of an algebraically related *static*
two-port transmission function. The static denominator is optimized
over two independent frequency offsets. The time-domain model has
no such offsets. See [Wang, Zhang and Jiang, Eq. 4 and Table I](
https://arxiv.org/pdf/2202.06960) and the precise substitution in
`Pair/Peak.lean`. Does pulse optimization reach that peak?

For $R\le1$ the answer is yes precisely on the diagonal. -/

theorem matching (hg : 0 < g) (hk : 0 < K) (hp : 0 < P) (hs : 0 < S)
    (cp : P^2 < 4*(g^2+K^2)) (cs : S^2 < 4*(g^2+K^2))
    (h : 4*K^2 ≤ (P+2*g)*(S+2*g)) :
    IsLUB (joint g K P S) (envelope g K P S) ↔ P = S :=
  high_iff hg hk hp hs cp cs h

/-! Near equality in this region would force three integrated squares
to be small. Put $m=(S+2g)/(2K)$, $M=(U+4K^2)/(2(S+2g))$ and
$N=S/\sqrt{\mathrm{envelope}}$. The residuals are $a-mb$,
$p-Ma$ and $s-Nb$. On their common zero locus, define
$D=Mx+Ny-K(m+1/m)$ and $G=N^2-M^2m^2$. Then $D'=Gb^2$ and
$(a-mb)'=mbD$. It follows that

$$mD^3-3GDb(a-mb)$$

has zero instantaneous derivative there. Its prescribed endpoint
change would be $m(S-P)^3/4$. The integrated derivative estimate
and compactness of the state ball exclude even approximate equality.
At $R=1$ the first square has zero coefficient in the two-cap estimate.
An additional one-cap inequality supplies the missing control.
-/

/-! ## A necessary band and a verified interval of exactness

For unequal positive budgets, even without the subcriticality
assumptions, the set of nonnegative couplings reaching $C$ is compact
and must lie strictly inside the following region.

$$1<R<1+\frac{(P+S)^2}{3(S-P)^2}.$$

This gives a strict uniform gap in the supremum outside the region.
It leaves open which points inside the region meet the ceiling. -/

theorem window (hg : 0 < g) (hp : 0 < P) (hs : 0 < S) (hne : P ≠ S)
    (h : K ∈ optimal_couplings g P S) :
    4*K^2/((P+2*g)*(S+2*g)) ∈ Ioo 1 (1+(P+S)^2/(3*(S-P)^2)) :=
  ⟨(one_lt_div (by positivity)).mpr (optimal_above hg hp hs hne h),
    optimal_below hg hp hs hne h⟩

/-! The upper edge comes from a moment inequality. At the ceiling the
two drives would be proportional to their neighboring amplitudes, with
$M=P+2g$ and $N=S/\sqrt C$. On that ideal locus the variable

$$T=M(1-x)+Ny-(P+S)/2$$

moves at speed $p^2+s^2$. So does the plane curve whose velocity is
$(p^2-s^2,2ps)$. The terminal displacements would be $P-S$ and
$m=2\sqrt{PS/R}$. The first moment of its second component about
$T=0$ would be $n=(S-P)(R-1)m/2$, by differentiating $ab$.

The proof handles departures from proportionality with a comparison
principle in `Band/Principle.lean`. For $h=P+S$ and every real $c,d,e$,
sharpness requires

$$c(P-S)+dm+en\le\int_{-h/2}^{h/2}\sqrt{c^2+(d+et)^2}\,dt.$$

Choose $(c,d,e)=(P-S,m,12n/h^2)$ and compare the norm with its
quadratic majorant. At the center the inequality is strict since
$(P-S)^2+m^2<h^2$. The result is the strict upper edge above.
-/

/-! The ceiling can actually be sharp off the diagonal. The following
closed interval of middle couplings works at one fixed unequal pair.
The small width is a limitation of the sufficient estimates. -/

theorem interval :
    Icc (1999999/1000000 : ℝ) (2000001/1000000) ⊆
      optimal_couplings 1 (1999972/1000000) (1999976/1000000) :=
  exact_interval

/-! The construction starts with the two proportional drives and
varies two midpoint parameters on a conserved quadratic surface.
A two-dimensional intermediate-value argument gives both required
endpoints at infinity. Uniform tail estimates and contraction then
provide finite pulse pairs from the exact initial preparation. The
general sufficient inequalities are checked in `optimal_strip`.
-/

/-! ## The strong-coupling limit

Take $p_0=\min(P,S)$ and $z=\min(\max(P,S),p_0+4g)$. At strong
coupling the optimal population tends to $4p_0z/(p_0+z+4g)^2$.
In particular, extra fluence in the larger budget ceases to help
in this limit when it exceeds the smaller budget by $4g$.
-/

theorem limit_value (hg : 0 < g) (hp : 0 < P) (hs : 0 < S) :
    Tendsto (fun J => sSup (joint g J P S)) atTop (𝓝 (fast_value g P S)) :=
  fast_limit hg hp hs

/-! The derivative of $ab$ controls the difference of the integrated
occupations of the two decaying states. This difference is $O(1/K)$
uniformly in duration. Optimizing the equal-occupation relaxation gives
the upper estimate. The converse follows by stopping a proportional
feedback trial just before either budget is exhausted and removing
its small seed by contraction. The proved $O(1/K)$ discrepancy is an
upper estimate. An exact first-order correction remains open.
-/

end Chain.UnequalNotebook
