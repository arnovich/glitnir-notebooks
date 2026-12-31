import Mathlib.Analysis.Calculus.Deriv.Slope
import Readout.Basic

/-! # Reaching a level before the load arrives

A comparison argument gives a first upward crossing of any level in
(0, 1.84] by time 65 if the load stays off. No tracking estimate is used.
-/

namespace Readout
open Set SAIF Filter

/-- While above a threshold, a rate at most −k brings f to it by time s.
The same sign condition prevents later excursions. -/
private theorem descend {a s b u k : ℝ} {f d : ℝ → ℝ}
    (has : a ≤ s) (hsb : s ≤ b) (hk : 0 ≤ k) (start : f a ≤ u + k * (s - a))
    (diff : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t)
    (rate : ∀ t ∈ Icc a b, u < f t → d t ≤ -k) :
    ∀ t ∈ Icc s b, f t ≤ u := by
  have sub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hsb
  have early : ∀ t ∈ Icc a s, f t + k * (t - s) ≤ u := by
    apply ceiling (f := fun t => f t + k * (t - s)) (d := fun t => d t + k * 1)
    · linarith
    · intro t ht
      exact ((diff t (sub ht)).mono sub).add
        (((hasDerivWithinAt_id t (Icc a s)).sub_const s).const_mul k)
    · intro t ht large
      have neg := mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr ht.2)
      linarith [rate t (sub ht) (by linarith)]
  have late : Icc s b ⊆ Icc a b := Icc_subset_Icc has le_rfl
  apply ceiling (d := d)
  · simpa using early s ⟨has, le_rfl⟩
  · exact fun t ht => (diff t (late ht)).mono late
  · exact fun t ht big => (rate t (late ht) big).trans (neg_nonpos.mpr hk)

/-- Lower comparison, obtained by changing the sign. -/
theorem rise {a s b u k : ℝ} {f d : ℝ → ℝ}
    (has : a ≤ s) (hsb : s ≤ b) (hk : 0 ≤ k) (start : u - k * (s - a) ≤ f a)
    (diff : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t)
    (rate : ∀ t ∈ Icc a b, f t < u → k ≤ d t) :
    ∀ t ∈ Icc s b, u ≤ f t := by
  have h := descend (f := -f) (d := -d) (u := -u) has hsb hk
    (by change -f a ≤ _; linarith) (fun t ht => (diff t ht).neg)
    (fun t ht big => neg_le_neg (rate t ht (neg_lt_neg_iff.mp big)))
  exact fun t ht => neg_le_neg_iff.mp (h t ht)

/-- If output stays low, the second sensor becomes small and supply rises. -/
private theorem high_supply {X : ℝ → State} (h : ResourceBounds 100 X)
    (low : ∀ t ∈ Icc (0 : ℝ) 65, X t 1 ≤ 46/25) :
    ∀ t ∈ Icc (48 : ℝ) 65, 2 ≤ control (X t) := by
  have sub : Icc (0 : ℝ) 65 ⊆ Icc 0 100 := Icc_subset_Icc le_rfl (by norm_num)
  let d (t : ℝ) := X t 3 - X t 2
  have hd : ∀ t ∈ Icc (0 : ℝ) 65,
      HasDerivWithinAt d (X t 1 - 2 - 3/100 * d t) (Icc 0 65) t := by
    intro t ht
    have H := hasDerivWithinAt_pi.mp ((h.run.left t (sub ht)).mono sub)
    rw [show X t 1 - 2 - 3/100 * d t = field 0 (X t) 3 - field 0 (X t) 2 by
      simp [d, field]; ring]
    exact (H 3).sub (H 2)
  have dn : ∀ t ∈ Icc (0 : ℝ) 65, d t ≤ 0 := by
    apply ceiling (by simp [d, h.run.start]) hd
    intro t ht big
    linarith [low t ht]
  have drop : ∀ t ∈ Icc (43 : ℝ) 65, d t ≤ -3 := by
    refine descend (k := 7/100) (by norm_num) (by norm_num) (by norm_num) ?_ hd ?_
    · norm_num [d, h.run.start]
    · intro t ht big
      linarith [low t ht]
  have small : ∀ t ∈ Icc (0 : ℝ) 65, X t 3 ≤ 1 := by
    apply ceiling (f := fun t => X t 3) (d := fun t => field 0 (X t) 3)
    · norm_num [h.run.start]
    · exact fun t ht => hasDerivWithinAt_pi.mp ((h.run.left t (sub ht)).mono sub) 3
    · intro t ht big
      change X t 1 - 8 * X t 2 * X t 3 - 3/100 * X t 3 ≤ 0
      have hd' : X t 3 - X t 2 ≤ 0 := dn t ht
      have hmul := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ X t 2) big.le
      linarith [low t ht]
  have sc : Icc (43 : ℝ) 65 ⊆ Icc 0 65 := Icc_subset_Icc (by norm_num) le_rfl
  have tiny : ∀ t ∈ Icc (48 : ℝ) 65, X t 3 ≤ 17/200 := by
    apply descend (a := 43) (k := 1/5) (d := fun t => field 0 (X t) 3)
      (by norm_num) (by norm_num) (by norm_num)
    · linarith [small 43 (by norm_num)]
    · intro t ht
      exact hasDerivWithinAt_pi.mp
        ((h.run.left t (sub (sc ht))).mono (sc.trans sub)) 3
    · intro t ht big
      change X t 1 - 8 * X t 2 * X t 3 - 3/100 * X t 3 ≤ _
      have hd' : X t 3 - X t 2 ≤ -3 := drop t ht
      have prod := mul_le_mul_of_nonneg_right (by linarith : 3 ≤ X t 2)
        (by linarith : 0 ≤ X t 3)
      linarith [low t (sc ht)]
  intro t ht
  have positive := h.nonnegative t ⟨by linarith [ht.1], by linarith [ht.2]⟩ 3
  apply (le_div_iff₀ (add_pos_of_pos_of_nonneg kappa_pos positive)).mpr
  unfold kappa alpha
  linarith [tiny t ht]

/-- The unloaded solution from zero reaches 1.84 at least once by 65. -/
theorem reaches {X : ℝ → State} (h : ResourceBounds 100 X) :
    ∃ t ∈ Icc (0 : ℝ) 65, 46/25 ≤ X t 1 := by
  by_contra! low
  have large := high_supply h (fun t ht => (low t ht).le)
  have diff (a : ℝ) (ha : 0 ≤ a) (i : Fin 5) (t : ℝ) (ht : t ∈ Icc a 65) :
      HasDerivWithinAt (fun s => X s i) (field 0 (X t) i) (Icc a 65) t := by
    have sub : Icc a 65 ⊆ Icc (0 : ℝ) 100 := Icc_subset_Icc ha (by norm_num)
    exact hasDerivWithinAt_pi.mp ((h.run.left t (sub ht)).mono sub) i
  have x₁ : ∀ t ∈ Icc (51 : ℝ) 65, 3/2 ≤ X t 0 := by
    refine rise (k := 1/2) (by norm_num) (by norm_num) (by norm_num) ?_
      (diff 48 (by norm_num) 0) ?_
    · linarith [h.nonnegative 48 (by norm_num) 0]
    · intro t ht small
      change _ ≤ control (X t) - X t 0
      linarith [large t ht]
  have x₂ : ∀ t ∈ Icc (55 : ℝ) 65, 19/10 ≤ X t 0 := by
    refine rise (k := 1/10) (by norm_num) (by norm_num) (by norm_num) ?_
      (diff 51 (by norm_num) 0) ?_
    · linarith [x₁ 51 (by norm_num)]
    · intro t ht small
      change _ ≤ control (X t) - X t 0
      linarith [large t ⟨by linarith [ht.1], ht.2⟩]
  have dy (t : ℝ) (ht : t ∈ Icc (55 : ℝ) 65) : 19/10 - X t 1 ≤ field 0 (X t) 1 := by
    have hp := h.before t ⟨by linarith [ht.1], by linarith [ht.2]⟩ 4
    have zero : X t 4 = 0 := le_antisymm hp.2 hp.1
    simpa [field, flux, zero] using x₂ t ht
  have y₁ : ∀ t ∈ Icc (59 : ℝ) 65, 3/2 ≤ X t 1 := by
    refine rise (k := 2/5) (by norm_num) (by norm_num) (by norm_num) ?_
      (diff 55 (by norm_num) 1) ?_
    · linarith [h.nonnegative 55 (by norm_num) 1]
    · intro t ht small
      linarith [dy t ht]
  have y₂ : ∀ t ∈ Icc (65 : ℝ) 65, 46/25 ≤ X t 1 := by
    refine rise (k := 3/50) (by norm_num) (by norm_num) (by norm_num) ?_
      (diff 59 (by norm_num) 1) ?_
    · linarith [y₁ 59 (by norm_num)]
    · intro t ht small
      linarith [dy t ⟨by linarith [ht.1], ht.2⟩]
  exact (low 65 (by norm_num)).not_ge (y₂ 65 (by norm_num))

/-- At the first crossing the left slope is nonnegative, so x is at least y. -/
theorem crossing {X : ℝ → State} (h : ResourceBounds 100 X)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (46/25)) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 65 ∧ X τ 1 = r ∧ r ≤ X τ 0 := by
  have sub : Icc (0 : ℝ) 65 ⊆ Icc 0 100 := Icc_subset_Icc le_rfl (by norm_num)
  let y (t : ℝ) := X t 1
  have cont : ContinuousOn y (Icc 0 65) :=
    fun t ht => ((hasDerivWithinAt_pi.mp (h.run.left t (sub ht)) 1).mono sub).continuousWithinAt
  have compact : IsCompact {t ∈ Icc (0 : ℝ) 65 | r ≤ y t} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le continuousOn_const cont) (fun _ ht => ht.1)
  obtain ⟨s, hs, level⟩ := reaches h
  obtain ⟨τ, ⟨ht, up⟩, first⟩ := compact.exists_isLeast ⟨s, hs, hr.2.trans level⟩
  have y0 : y 0 = 0 := by simp [y, h.run.start]
  have pos : 0 < τ := lt_of_le_of_ne ht.1 (by intro eq; rw [← eq, y0] at up; exact hr.1.not_ge up)
  have st : Icc 0 τ ⊆ Icc (0 : ℝ) 65 := Icc_subset_Icc le_rfl ht.2
  obtain ⟨v, hv, eq⟩ := intermediate_value_Icc pos.le (cont.mono st)
    (show r ∈ Icc (y 0) (y τ) from ⟨by rw [y0]; exact hr.1.le, up⟩)
  have same : τ = v := le_antisymm (first ⟨st hv, eq.ge⟩) hv.2
  have hit : y τ = r := same.symm ▸ eq
  have hd : HasDerivWithinAt y (field 0 (X τ) 1) (Icc 0 τ) τ :=
    (hasDerivWithinAt_pi.mp (h.run.left τ (sub ht)) 1).mono (st.trans sub)
  have sign : 0 ≤ field 0 (X τ) 1 := by
    have left := hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT pos)
    apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl τ)).mp left)
    filter_upwards [Icc_mem_nhdsLT pos, self_mem_nhdsWithin] with t hm hlt
    have small : y t ≤ r :=
      le_of_not_gt fun big => (not_le_of_gt hlt) (first ⟨st hm, big.le⟩)
    rw [slope_def_field, hit]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr small) (sub_nonpos.mpr (le_of_lt hlt))
  have hp := h.before τ (sub ht) 4
  have zero : X τ 4 = 0 := le_antisymm hp.2 hp.1
  refine ⟨τ, pos, ht.2, hit, ?_⟩
  change X τ 1 = r at hit
  simpa [field, flux, zero, hit] using sign

end Readout
