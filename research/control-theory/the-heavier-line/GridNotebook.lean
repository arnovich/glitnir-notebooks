import Upgrade.Motion

/-! # When a stronger line stops a grid from settling

A generator feeds a city through two junctions. Four equal power lines join them. If one
line is replaced by a stronger one, can the grid lose a load that it carried before?

A source sends power $P$ to a sink through junctions $a$ and $b$. The lines run from the
source to $a$, from $a$ to the sink, from the source to $b$, and from $b$ to the sink. Each
node $j$ has a phase $\theta_j$. A line of capacity $k$ carries $k\sin(\theta_i-\theta_j)$
from node $i$ to node $j$. Adding up the lines at each node gives the net power $F_j$ that
leaves it. With inertia $m_j$ and damping $d$, the phases follow the swing equation
$$
\theta_j'=\omega_j,\qquad m_j\omega_j'=P_j-F_j(\theta)-d\,\omega_j.
$$
Here $P_j$ is $P$ at the source, $-P$ at the sink and zero at the junctions. The grid
**settles** if every phase difference converges.

`Swing` is this equation. The list `k` holds the four capacities in the order above. `1` is
the equal grid, and `Function.update 1 i c` changes line `i` to capacity `c`.
-/

namespace Upgrade.Notebook
open Real Set Filter Topology

/-- Every start has exactly one motion for all later times. -/
theorem motion (k : Lines) (P : ℝ) (m : Phases) (d : ℝ) (θ₀ ω₀ : Phases) :
    ∃ θ ω, (Swing k P m d θ ω ∧ θ 0 = θ₀ ∧ ω 0 = ω₀) ∧
      ∀ θ' ω', Swing k P m d θ' ω' → θ' 0 = θ₀ → ω' 0 = ω₀ →
        ∀ t ≥ 0, θ' t = θ t ∧ ω' t = ω t := by
  obtain ⟨θ, ω, h, hθ, hω⟩ := swing_exists k P m d θ₀ ω₀
  exact ⟨θ, ω, ⟨h, hθ, hω⟩, fun _ _ h' hθ' hω' =>
    swing_unique h' h (hθ'.trans hθ.symm) (hω'.trans hω.symm)⟩

/-! ## The most power a settled grid can carry

If the phase differences are constant, each junction passes on what it receives. The set
`carried k` holds the loads for which this is possible.

The equal grid can carry two units, with all four differences equal to $\pi/2$. Let the
lines through $a$ have differences $x,y$ and those through $b$ have $u,v$. Both routes join
the same two ends, so
$$
x+y=u+v.
$$
Raise the first line through $a$ to capacity $c>1$. It then needs a smaller difference $x$
to pass on the same power, since $c\sin x=\sin y$. The other three differences cannot
all stay at $\pi/2$, and the total falls below two.
-/

/-- Two units is the most that the equal grid can carry. -/
theorem equal_limit : IsGreatest (carried 1) 2 :=
  balanced_best

/-- Making any one line stronger or weaker lowers the limit. -/
theorem any_change (i : Fin 4) {c : ℝ} (hc : c ≠ 1) :
    ∃ M < 2, IsGreatest (carried (Function.update 1 i c)) M :=
  changed_worse i hc

/-- Once a line has at least twice its old capacity, the limit is at most 1.9. -/
theorem heavier_limit {i : Fin 4} {c : ℝ} (hc : 2 ≤ c) {P : ℝ}
    (h : P ∈ carried (Function.update 1 i c)) : P ≤ 19 / 10 :=
  doubled_le hc h

/-! ## The equal grid settles

For $0\le P<2$ all four differences rest at $\alpha=\arcsin(P/2)$. Near that state the
kinetic energy plus the energy stored in the lines controls the speeds and the differences.
Damping lowers this energy, so a small disturbance stays small. The speeds then vanish,
which forces the flows, and so the differences, to their resting values.
-/

/-- Every small enough disturbance dies out. -/
theorem settles {P : ℝ} (hP : 0 ≤ P) (hP2 : P < 2) {m : Phases} (hm : ∀ j, 0 < m j)
    {d : ℝ} (hd : 0 < d) :
    ∃ δ > 0, ∀ θ ω, Swing 1 P m d θ ω →
      (∀ j, |ω 0 j| < δ ∧ |across (θ 0) j - arcsin (P / 2)| < δ) →
      (∀ j, Tendsto (fun t => ω t j) atTop (𝓝 0)) ∧
        ∀ j, Tendsto (fun t => across (θ t) j) atTop (𝓝 (arcsin (P / 2))) :=
  balanced_settles hP hP2 hm hd

/-! ## The stronger grid never does

Suppose the phase differences converge. Then the flows converge, damping makes the speeds
converge, and the limits must balance the load at every node. So a load outside
`carried k` rules out settling, from every start and not only from nearby ones.
-/

/-- At a load that no settled state carries, no motion settles. -/
theorem never {k : Lines} {P : ℝ} (hP : P ∉ carried k) {m : Phases} (hm : ∀ j, 0 < m j)
    {d : ℝ} (hd : 0 < d) {θ ω : ℝ → Phases} (h : Swing k P m d θ ω) : ¬ Settles θ :=
  never_settles hP hm hd h

/-- Between 1.9 and 2 the equal grid settles, and every grid with one stronger line fails. -/
theorem paradox {P : ℝ} (hP : 19 / 10 < P) (hP2 : P < 2) {m : Phases} (hm : ∀ j, 0 < m j)
    {d : ℝ} (hd : 0 < d) :
    (∃ δ > 0, ∀ θ ω, Swing 1 P m d θ ω →
      (∀ j, |ω 0 j| < δ ∧ |across (θ 0) j - arcsin (P / 2)| < δ) → Settles θ) ∧
    ∀ i c, 2 ≤ c → ∀ θ ω, Swing (Function.update 1 i c) P m d θ ω → ¬ Settles θ := by
  refine ⟨?_, fun i c hc => upgrade_breaks i hc hm hd hP⟩
  obtain ⟨δ, hδ, h⟩ := balanced_settles (by linarith) hP2 hm hd
  exact ⟨δ, hδ, fun θ ω hs h0 => settles_of_across (h θ ω hs h0).2⟩

/-! ## Scope

This is one small network, with every capacity equal before the change. The window from 1.9
to 2 is proved. It is not the widest possible one. The effect itself was known:
[Witthaut and Timme](https://doi.org/10.1088/1367-2630/14/8/083036) showed that added or stronger lines
can destroy the settled state of a grid. We have not found an earlier proof that covers every
line of such a network and every start.
-/

end Upgrade.Notebook
