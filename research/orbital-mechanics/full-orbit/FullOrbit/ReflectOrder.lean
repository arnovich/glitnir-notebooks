import FullOrbit.ReflectChord

/-! Pairing around π reduces the weighted integral comparison to
cross products of clipped kernels. -/

noncomputable section
namespace FullOrbit.Reflect
open Real Set

/-- A nonnegative excess source with slower growth at the earlier
of two points equidistant from π. -/
structure Shape (d : ℝ) (r : ℝ → ℝ) : Prop where
  cont : ContinuousOn r (Icc 0 d)
  nonneg : ∀ x ∈ Icc 0 d, 0 ≤ r x
  early : ∀ x y, 0 ≤ x → x ≤ y → y ≤ π → y ≤ d →
    r x * ker y ≤ r y * ker x
  late : ∀ x, 0 ≤ x → x ≤ π → 2*π-x ≤ d → r x ≤ r (2*π-x)

def weighted (r : ℝ → ℝ) (s z : ℝ) : ℝ :=
  K (s-π+z)*r (π-z) + K (s-π-z)*r (π+z)

def reference (s z : ℝ) : ℝ := pair s z * ker (π-z)

lemma ref_nn (s z : ℝ) : 0 ≤ reference s z := mul_nonneg (pair_nn _ _) (ker_nn _)

lemma ordinary_order {s d z : ℝ} (hd : d < 2*π) (hs : s ∈ Ioc 0 d) (hz : 0 ≤ z) :
    K (s-z) * ker d ≤ K (d-z) * ker s := by
  have hp := ker_pos hs.1 (hs.2.trans_lt hd)
  have hq := ker_pos (hs.1.trans_le hs.2) hd
  rw [← div_le_div_iff₀ hp hq]
  have eg (t : ℝ) : K (t-z) / ker t = Chord.g t z := by
    rw [K,ker_sq,ker_sq,Chord.g,Chord.ramp,Chord.h,Chord.h]
    exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)
  rw [eg,eg]
  exact Chord.g_le hd hz hs

variable {d s y z : ℝ} {r : ℝ → ℝ}

lemma plus_order (hd : d < 2*π) (hs : s ∈ Icc 0 d)
    (hz : z ∈ Icc 0 π) (hy : y ∈ Icc 0 π) :
    K (s-π-z) * pair d y ≤ K (d-π-z) * pair s y := by
  by_cases hn : s-π-z ≤ 0
  · rw [k_zero hn,zero_mul]
    exact mul_nonneg (k_nn _) (pair_nn _ _)
  have hx : s-π ∈ Ioc 0 (d-π) := ⟨by linarith [hz.1],by linarith [hs.2]⟩
  have hl : d-π < 2*π := by linarith [pi_pos]
  have a := ordinary_order hl hx hz.1
  have b := pair_order hd hs (left_mem_Icc.mpr pi_pos.le) hy
  have u := hx.1.le.trans hx.2
  simp only [pair,sub_zero,add_zero,k_eq hx.1.le,k_eq u] at b
  have c := mul_le_mul_of_nonneg_right a (pair_nn d y)
  have e := mul_le_mul_of_nonneg_left b (k_nn (d-π-z))
  apply le_of_mul_le_mul_right _ (ker_pos (hx.1.trans_le hx.2) hl)
  unfold pair at *
  linarith only [c,e]

private lemma paired_difference (R : Shape d r) (hd : d < 2*π) (hs : s ∈ Icc 0 d)
    (hz : z ∈ Icc 0 π) (hy : y ∈ Icc 0 π) :
    0 ≤ (r (π+z)-r (π-z)) *
      (K (d-π-z)*pair s y-K (s-π-z)*pair d y) := by
  rcases le_total (π+z) d with hi|hi
  · have h := R.late (π-z) (by linarith [hz.2]) (by linarith [hz.1]) (by linarith)
    rw [show 2*π-(π-z)=π+z by ring] at h
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (plus_order hd hs hz hy))
  rw [k_zero (show d-π-z ≤ 0 by linarith),k_zero (show s-π-z ≤ 0 by linarith [hs.2])]
  simp

private lemma symmetric_order (R : Shape d r) (hd : d < 2*π) (hs : s ∈ Icc 0 d)
    (hz : z ∈ Icc 0 π) (hy : y ∈ Icc z π) :
    0 ≤ (r (π-z)*ker (π-y) - r (π-y)*ker (π-z)) *
      (pair d z*pair s y-pair s z*pair d y) := by
  by_cases hi : π-z ≤ d
  · exact mul_nonneg (sub_nonneg.mpr (R.early _ _ (by linarith [hy.2])
      (by linarith [hy.1]) (by linarith [hz.1]) hi)) (sub_nonneg.mpr (pair_order hd hs hz hy))
  have p := hz.1
  simp only [pair,k_zero (show s-π+z ≤ 0 by linarith [hs.2]),
    k_zero (show s-π-z ≤ 0 by linarith [hs.2]),k_zero (show d-π+z ≤ 0 by linarith),
    k_zero (show d-π-z ≤ 0 by linarith)]
  simp

private lemma ordered (R : Shape d r) (hd : d < 2*π) (hs : s ∈ Icc 0 d)
    (hz : z ∈ Icc 0 π) (hy : y ∈ Icc z π) :
    weighted r s z * reference d y + weighted r s y * reference d z ≤
      weighted r d z * reference s y + weighted r d y * reference s z := by
  have hy' : y ∈ Icc 0 π := ⟨hz.1.trans hy.1,hy.2⟩
  have a := mul_nonneg (paired_difference R hd hs hz hy') (ker_nn (π-y))
  have b := mul_nonneg (paired_difference R hd hs hy' hz) (ker_nn (π-z))
  have c := symmetric_order R hd hs hz hy
  unfold weighted reference
  unfold pair at a b c ⊢
  linarith only [a,b,c]

lemma weighted_order (R : Shape d r) (hd : d < 2*π) (hs : s ∈ Icc 0 d)
    (hz : z ∈ Icc 0 π) (hy : y ∈ Icc 0 π) :
    weighted r s z * reference d y + weighted r s y * reference d z ≤
      weighted r d z * reference s y + weighted r d y * reference s z := by
  rcases le_total z y with h|h
  · exact ordered R hd hs hz ⟨h,hy.2⟩
  rw [add_comm, add_comm (weighted r d z * _)]
  exact ordered R hd hs hy ⟨h,hz.2⟩

end FullOrbit.Reflect
