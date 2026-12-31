import SaltPulse.Example
import SaltPulse.Outcome

/-!
# Consequences for two pulse orders

The conclusions here concern the full absolute-value equation both before
and after release. Forcing and salinity are nondimensional.
-/
noncomputable section
namespace SaltPulse
open Set MeasureTheory Filter
open scoped Topology

/-- At every interior low time the ambiguity interval is nonempty. At every
interior high time in that interval the two orders give opposite limits. -/
theorem opposed {b k W R c e : ℝ} (hb : 0 < b) (hk : b < k)
    (hw : 0 ≤ W) (hr : 0 ≤ R)
    (hc : c ∈ Icc (0:ℝ) 1) (C : W = 2*(travel b 1 - travel b c))
    (he : e ∈ Icc (0:ℝ) 1) (E : W = 2*travel b e)
    (L : 2*travel k c < R) (U : R < 2*(travel k 1 - travel k e)) :
    ∃ x y u v,
      Run (W+R) (sandwich b k W R) x y ∧
      Run (W+R) (sandwich k b R W) u v ∧
      Tendsto (salt ∘ y) atTop (𝓝 reversedSalt) ∧ Tendsto (salt ∘ v) atTop (𝓝 (3/8)) := by
  have T := add_nonneg hw hr
  have A := middle_admitted hb hk hw hr
  have B := edges_admitted hb hk hw hr
  obtain ⟨x,y,H,_⟩ := run_well_posed T A
  obtain ⟨u,v,G,_⟩ := run_well_posed T B
  obtain ⟨p,hp,_⟩ := well_posed T A.integrable
  obtain ⟨q,hq,_⟩ := well_posed T B.integrable
  have X := (same_side T A hp H.pulse).2.mp ((middle hb hk hw hr hc C hp).2.mpr L)
  have Y : u (W+R) < 1 := by
    exact lt_of_not_ge (fun h => U.not_ge ((edges hb hk hw hr he E hq).1.mp
      ((same_side T B hq G.pulse).1.mpr h)))
  have P := pulse_low T (fun t ht => (sq_nonneg _).trans (B.bounds t ht).1) G.pulse
    (W+R) ⟨T,le_rfl⟩
  exact ⟨x,y,u,v,H,G,H.reverses X,G.recovers P Y⟩

theorem always_reverses {b k W R : ℝ} (hb : 0 < b) (hk : b < k)
    (hw : 2*travel b 1 < W) (hr : 0 ≤ R) :
    ∀ q, Admissible b k W R q → Reversal (W+R) q := by
  have Z := travel_strict hb (show (0:ℝ) < 1 by norm_num)
  rw [travel_zero] at Z
  have T : 0 ≤ W+R := by linarith
  intro q a
  obtain ⟨x,h,_⟩ := well_posed T a.integrable
  obtain ⟨u,g,_⟩ := pulse_well_posed T a
  exact (reversal_iff T a g).mpr ((same_side T a h g).2.mp
    (long_strict hb hk T a h hw hr))

namespace Example

/-- The two salinity endpoints, with exact post-release behavior. -/
theorem salt_pair :
    ∃ x y u v, Run horizon highMiddle x y ∧ Run horizon highEdges u v ∧
      salt (x horizon) = 21/26 ∧ salt (u horizon) = 147/248 ∧
      Tendsto (salt ∘ y) atTop (𝓝 reversedSalt) ∧ Tendsto (salt ∘ v) atTop (𝓝 (3/8)) := by
  obtain ⟨x,u,h,g,A,B⟩ := pair
  have H := forward_pulse horizon_pos.le
    (fun t ht => (sq_nonneg _).trans (middle_input.bounds t ht).1) h (by linarith)
  have G := forward_pulse horizon_pos.le
    (fun t ht => (sq_nonneg _).trans (edges_input.bounds t ht).1) g (by linarith)
  obtain ⟨y,Y,_⟩ := continuation (show -1 ≤ x horizon by linarith)
  obtain ⟨v,V,_⟩ := continuation (show -1 ≤ u horizon by linarith)
  have first : Run horizon highMiddle x y := ⟨H,Y⟩
  have second : Run horizon highEdges u v := ⟨G,V⟩
  refine ⟨x,y,u,v,first,second,?_,?_,first.reverses (by linarith),
    second.recovers (by linarith) (by linarith)⟩
  · rw [A,salt]
    norm_num
  · rw [B,salt]
    norm_num

/-- The two drivers are symmetric around the same midpoint. -/
theorem matched_symmetry (t : ℝ) :
    highMiddle (horizon-t) = highMiddle t ∧ highEdges (horizon-t) = highEdges t := by
  refine ⟨symmetric _ _ _ _ _,?_⟩
  unfold horizon
  rw [add_comm (2*r) r]
  exact symmetric _ _ _ _ _

/-- Any statistic obtained by integrating a function of the level agrees.
The functions of time in question are integrable even for arbitrary g,
because these histories each take just two values. -/
theorem forcing_histogram (g : ℝ → ℝ) :
    IntervalIntegrable (g ∘ forcing ∘ highMiddle) volume 0 horizon ∧
    IntervalIntegrable (g ∘ forcing ∘ highEdges) volume 0 horizon ∧
    (∫ t in (0:ℝ)..horizon, g (forcing (highMiddle t))) =
      (∫ t in (0:ℝ)..horizon, g (forcing (highEdges t))) :=
  same_histogram (g ∘ forcing)

#print axioms salt_pair
end Example
end SaltPulse
