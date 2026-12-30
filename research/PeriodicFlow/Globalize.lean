import PeriodicFlow.Segment
import PeriodicFlow.Unique

/-! Extension from a uniform local lifespan and an amplitude estimate.
Uniqueness on overlaps lets the finite solutions define one path on the half-line. -/
noncomputable section
namespace PeriodicFlow
open Set Filter Topology

def window (B : ℝ) : ℝ := ((1 / 8) / (B + 1)) ^ 2

theorem window_spec {B : ℝ} (hb : 0 ≤ B) :
    0 < window B ∧ Real.sqrt (window B) * (B + 1) ≤ 1 / 8 := by
  unfold window
  refine ⟨by positivity, ?_⟩
  rw [Real.sqrt_sq (by positivity), div_mul_cancel₀ _ (by positivity)]

variable {G E : Type*} [AddCommGroup G] [DecidableEq G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {n : G → E} {r : G → ℝ} {S T : ℝ} {u v : ℝ → G → E}

theorem Segment.congr (hu : Segment n r T u) (he : EqOn u v (Icc 0 T)) :
    Segment n r T v := by
  constructor
  · intro j
    obtain ⟨hc, f, hf, hs, hb⟩ := hu.smooth j
    refine ⟨fun k => (hc k).congr ?_, f, hf, hs, ?_⟩
    · intro s h
      simp only [he h]
    · intro s h k
      rw [← he h]
      exact hb s h k
  · intro k s hs
    rw [← he (Ioo_subset_Icc_self hs)]
    apply (hu.eqn k s hs).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
    rw [he ht]

/-- Full trajectories agree with every smooth Fourier solution while it exists. -/
def GlobalFlow (n : G → E) (r : G → ℝ) (x : G → E) (u : ℝ → G → E) : Prop :=
  u 0 = x ∧ (∀ T : ℝ, 0 ≤ T → Segment n r T u) ∧
  ∀ (T : ℝ) (v : ℝ → G → E), Evolution n r T v → v 0 = x → EqOn u v (Icc 0 T)

variable [Countable G] [CompleteSpace E]

theorem assemble (hn : ∀ k ≠ 0, ‖n k‖ = 1) (hr : ∀ k, 0 ≤ r k)
    (hadd : ∀ k p, r k ≤ r p + r (k-p)) {x : G → E}
    (finite : ∀ T : ℝ, 0 ≤ T → ∃ u, Segment n r T u ∧ u 0 = x) :
    ∃ u, GlobalFlow n r x u := by
  choose v hv using fun t : ℝ => finite (max 0 t) (le_max_left _ _)
  let u := fun t => v t t
  refine ⟨u, (hv 0).2, ?_, ?_⟩
  · intro T ht
    apply ((hv T).1.restrict (le_max_right _ _)).congr
    intro t h
    have hu := (hv T).1.restrict (h.2.trans (le_max_right _ _))
    have hw := (hv t).1.restrict (le_max_right _ _)
    exact evolution_unique hn hr (hu.evolution hn hr hadd) (hw.evolution hn hr hadd)
      ((hv T).2.trans (hv t).2.symm) t (right_mem_Icc.mpr h.1)
  · intro T w hw hw0 t ht
    have h := (hv T).1.restrict (le_max_right _ _)
    have ht' := (hv t).1.restrict (le_max_right _ _)
    have h₁ := evolution_unique hn hr (ht'.evolution hn hr hadd)
      ((h.restrict ht.2).evolution hn hr hadd) ((hv t).2.trans (hv _).2.symm)
      t (right_mem_Icc.mpr ht.1)
    exact h₁.trans (evolution_unique hn hr (h.evolution hn hr hadd) hw
      ((hv _).2.trans hw0.symm) t ht)

theorem continue_by_steps (hn : ∀ k ≠ 0, ‖n k‖ = 1) (hr : ∀ k, 0 ≤ r k)
    (hadd : ∀ k p, r k ≤ r p + r (k-p)) {x : G → E} (hx : Rapid r x)
    (start : ∀ (y : G → E) (D : ℝ), Rapid r y → 0 < D →
      Real.sqrt D * (mass (velocity r y) + 1) ≤ 1 / 8 →
      ∃ u, Segment n r D u ∧ u 0 = y)
    (join : ∀ {S T : ℝ} {u v : ℝ → G → E}, 0 < S → 0 < T →
      Segment n r S u → Segment n r T v → u S = v 0 →
      ∃ w, Segment n r (S + T) w ∧ w 0 = u 0)
    (control : ∃ B : ℝ, 0 ≤ B ∧ ∀ (T : ℝ) (u : ℝ → G → E), Evolution n r T u → u 0 = x →
      ∀ t ∈ Icc (0 : ℝ) T, mass (velocity r (u t)) ≤ B) :
    ∃ u, GlobalFlow n r x u := by
  obtain ⟨B, hB, bound⟩ := control
  let K := max B (mass (velocity r x))
  let D := window K
  obtain ⟨pos, size⟩ := window_spec (hB.trans (le_max_left B (mass (velocity r x))))
  have step (y : G → E) (hy : Rapid r y) (small : mass (velocity r y) ≤ K) :
      ∃ v, Segment n r D v ∧ v 0 = y := by
    refine start y D hy pos (le_trans ?_ size)
    exact mul_le_mul_of_nonneg_left (add_le_add_left small _) (Real.sqrt_nonneg _)
  have many (m : ℕ) : ∃ u, Segment n r (m * D + D) u ∧ u 0 = x := by
    induction m with
    | zero => simpa using step x hx (le_max_right _ _)
    | succ m ih =>
      obtain ⟨u, hu, hu0⟩ := ih
      have hp : 0 < m * D + D := add_pos_of_nonneg_of_pos
        (mul_nonneg (Nat.cast_nonneg _) pos.le) pos
      have he := right_mem_Icc.mpr hp.le
      obtain ⟨v, hv, hv0⟩ := step _ (hu.smooth.atTime hr _ he)
        ((bound _ _ (hu.evolution hn hr hadd) hu0 _ he).trans (le_max_left _ _))
      obtain ⟨w, hw, hw0⟩ := join hp pos hu hv hv0.symm
      rw [Nat.cast_succ, add_mul, one_mul]
      exact ⟨w, hw, hw0.trans hu0⟩
  apply assemble hn hr hadd
  intro T _
  obtain ⟨m, hm⟩ := exists_nat_gt (T / D)
  obtain ⟨u, hu, hu0⟩ := many m
  exact ⟨u, hu.restrict (((div_lt_iff₀ pos).mp hm).le.trans
    (le_add_of_nonneg_right pos.le)), hu0⟩

end PeriodicFlow
