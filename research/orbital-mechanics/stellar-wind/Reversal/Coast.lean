import Reversal.Future
import Reversal.Long
import Reversal.Short

/-!
# From energy signs to all future radii

During the coast with fixed mass μ, twice the energy E₂ is constant.
When negative it gives an upper bound on the radius. When positive,
(rp)' = E₂ + μ/r makes the product rp grow at least linearly. The
global speed bound then forces r to tend to infinity.
-/

noncomputable section
namespace Reversal
open Set Real OrbitLoss Filter

variable {a t : ℝ} {θ r p : ℝ → ℝ}

private lemma conserved (ha : a ∈ Icc (0:ℝ) (3/5)) (ht : π ≤ t)
    (n : Newton t θ (stopped a) r p) :
    energy₂ (3/5) (r t) (p t) = energy₂ (3/5) (r π) (p π) := by
  rcases ht.eq_or_lt with he|hl
  · rw [he]
  let e := fun u => energy₂ (stopped a u) (r u) (p u)
  have hn (u : ℝ) (hu : u ∈ Icc 0 t) := (n.positive u hu).ne'
  have hc : ContinuousOn e (Icc 0 t) :=
    ((n.cp.pow 2).add (continuousOn_const.div (n.cr.pow 2)
      (fun u hu => pow_ne_zero 2 (hn u hu)))).sub
        (((continuousOn_const.sub (stopped_law ha (pi_pos.le.trans ht)).cont).const_mul 2).div n.cr hn)
  have hd (u : ℝ) (hu : u ∈ Ioo π t) : HasDerivAt e 0 u := by
    have hu' : HasDerivAt (stopped a) 0 u :=
      (hasDerivAt_const u (3/5:ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hu.1) (fun _ h => stopped_after ha (le_of_lt h)))
    simpa only [e,mul_zero,zero_mul] using power n ⟨pi_pos.trans hu.1,hu.2⟩ hu'
  obtain ⟨_,_,h⟩ := gain hl (hc.mono (Icc_subset_Icc_left pi_pos.le)) (d := fun _ => 0) hd
  simpa [e,stopped_after ha ht,stopped_after ha (le_refl π),sub_eq_zero] using h

/-- The short first pulse gives a bounded radius over the entire future. -/
theorem remains_bounded (n : ∀ T : ℝ, 0 ≤ T → Newton T θ (stopped (3/20)) r p) :
    ∃ R : ℝ, ∀ t : ℝ, 0 ≤ t → r t ≤ R := by
  have ha : (3:ℝ)/20 ∈ Icc 0 (3/5) := by norm_num
  have hi := n π pi_pos.le
  obtain ⟨s,_,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr pi_pos.le) hi.cr
  have he := short_first (observed hi)
  refine ⟨max (r s) ((4/5) / -energy₂ (3/5) (r π) (p π)),?_⟩
  intro t ht
  rcases le_total t π with h|h
  · exact le_max_of_le_left (hm ⟨ht,h⟩)
  have hr := (n t ht).positive t (right_mem_Icc.mpr ht)
  apply le_max_of_le_right
  rw [le_div_iff₀ (neg_pos.mpr he)]
  have heq := conserved ha h (n t ht)
  have hl : -(4/5) / r t ≤ energy₂ (3/5) (r π) (p π) := by
    rw [← heq,energy₂]
    rw [neg_div]
    norm_num
    positivity
  linarith [(div_le_iff₀ hr).mp hl]

private lemma virial (n : ∀ T : ℝ, 0 ≤ T → Newton T θ (stopped (9/20)) r p)
    (ht : π < t) :
    energy₂ (3/5) (r π) (p π) * (t - π) ≤ r t * p t - r π * p π := by
  have ha : (9:ℝ)/20 ∈ Icc 0 (3/5) := by norm_num
  have m := n t (pi_pos.trans ht).le
  let f := fun u => r u * p u
  let d := fun u => energy₂ (3/5) (r π) (p π) + (2/5)/(r u)
  have hd (u : ℝ) (hu : u ∈ Ioo π t) : HasDerivAt f (d u) u := by
    have hi : u ∈ Ioo 0 t := ⟨pi_pos.trans hu.1,hu.2⟩
    have hr := m.positive u (Ioo_subset_Icc_self hi)
    convert (m.dr u hi).mul (m.dp u hi) using 1
    unfold d
    rw [← conserved ha hu.1.le (m.restrict hu.2.le),energy₂,stopped_after ha hu.1.le]
    field_simp
    ring
  obtain ⟨s,hs,h⟩ := gain (f := f) ht ((m.cr.mul m.cp).mono (Icc_subset_Icc_left pi_pos.le)) hd
  have hr := m.positive s ⟨(pi_pos.trans hs.1).le,hs.2.le⟩
  have hl : 0 ≤ (2/5) / (r s) := by positivity
  change _ ≤ f t - f π
  rw [h]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hl) (sub_nonneg.mpr ht.le)

/-- The long first pulse makes the orbital radius tend to infinity. -/
theorem escapes (n : ∀ T : ℝ, 0 ≤ T → Newton T θ (stopped (9/20)) r p) :
    Tendsto r atTop atTop := by
  have ha : (9:ℝ)/20 ∈ Icc 0 (3/5) := by norm_num
  have he := long_first (observed (n π pi_pos.le))
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max (π+1) (π + (b-r π*p π) / energy₂ (3/5) (r π) (p π)),?_⟩
  intro t ht
  obtain ⟨hl,hu⟩ := max_le_iff.mp ht
  have h : π < t := by linarith
  have ht₀ := (pi_pos.trans h).le
  have m := n t ht₀
  have h₁ := (div_le_iff₀ he).mp (show (b-r π*p π) / energy₂ (3/5) (r π) (p π) ≤ t-π
    by linarith)
  have h₂ := (LongWind.strip m.motion m.turn (stopped_law ha ht₀) ht₀).2.2
  have h₃ : p t ≤ 1 := (le_abs_self _).trans (h₂.trans (stopped_law ha ht₀).finish)
  have h₄ := mul_le_of_le_one_right (m.positive _ (right_mem_Icc.mpr ht₀)).le h₃
  linarith [virial n h]

end Reversal
