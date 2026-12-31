import Pair.Low

/-! # A logarithmic window for the low branch

The pointwise version of the finite-shot estimate allows direct
integration with an exponential weight. -/
namespace Chain
open Set
noncomputable section

variable {g K T r h v η : ℝ} {w : ℝ → Shoot.Point}

/-- Rate in a sufficient finite-duration bound for the small-budget pulse. -/
def shotRate (K r h : ℝ) : ℝ := h*(K-r)/(3*K+r)

theorem Shoot.Shot.exponential (q : Shoot.Shot K T r h v w)
    (ht : 0 < T) (hh : 0 < h) (hr : h < r) (hk : r < K) (hv : v ∈ Icc 0 r)
    (hit : w T 0 = r) :
    Real.exp (shotRate K r h*T)*(h^2-(w T 1)^2) ≤ 2*h^2 := by
  let α := shotRate K r h
  let f := fun t => Real.exp (α*t)*(h-w t 1)
  let d := fun t => Real.exp (α*t)*(α*(h-w t 1)-((w t 2)^2+(w t 3)^2))
  have hr0 := hh.trans hr
  have hK := hr0.trans hk
  have hkr := sub_pos.mpr hk
  have fall : AntitoneOn f (Icc 0 T) := by
    refine Shoot.decreasing (d := d) ?_ ?_
    · intro t h
      have sub : Icc 0 T ⊆ Icc (-T) T := Icc_subset_Icc (neg_nonpos.mpr ht.le) le_rfl
      have H := hasDerivWithinAt_pi.mp ((q.orbit t (sub h)).mono sub) 1
      refine (((hasDerivAt_id' t).const_mul α).exp.hasDerivWithinAt.mul
        (H.const_sub _)).congr_deriv ?_
      simp [d,Shoot.field]
      ring
    · intro t h'
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      apply sub_nonpos.mpr
      unfold α shotRate
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      have b := q.range ht hh hit
      have hi := (q.d_mono h' (right_mem_Icc.mpr ht.le) h'.2).trans b.2
      have hd := q.d_nonneg h'
      linear_combination q.instant ht hh hr hk hv hit h' +
        (K-r)*(w t 1) * hi
  have H := fall (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  simp [f,q.center,Shoot.seed] at H
  have b := q.range ht hh hit
  change Real.exp (α*T)*(h^2-(w T 1)^2) ≤ _
  have bd := b.1
  linear_combination (h+w T 1) * H + h * b.2

/-- This particular half-duration suffices. -/
def shotLength (K r h η : ℝ) : ℝ :=
  Real.log (1+2*h^2/(r^2*η^2))/shotRate K r h

theorem logarithmic_shot (hh : 0 < h) (hr : h < r) (hk : r < K)
    (eq : g = r-h) (hη : 0 < η) :
    let T := shotLength K r h η
    0 < T ∧ ∃ (p s : ℝ → ℝ) (z : Amplitudes), Continuous p ∧ Continuous s ∧
      Prepared z (-T) ∧ Motion g K p s (-T) T z ∧ fluence p (-T) T ≤ 2*h ∧
      fluence s (-T) T ≤ 2*h ∧ (h/r)^2-4*η ≤ (z.y T)^2 := by
  let T := shotLength K r h η
  have hr0 := hh.trans hr
  have hK := hr0.trans hk
  have hd := sub_pos.mpr hk
  have ha : 0 < shotRate K r h := by unfold shotRate; positivity
  have he : 1 < 1+2*h^2/(r^2*η^2) := lt_add_of_pos_right _ (by positivity)
  have ht : 0 < T := div_pos (Real.log_pos he) ha
  obtain ⟨v,hv,w,q,hit⟩ := Shoot.hit_target ht hh hr hk
  have hx := q.exponential ht hh hr hk hv hit
  have sl : h^2-(w T 1)^2 ≤ r^2*η^2 := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos (shotRate K r h*T))
    apply hx.trans
    have H : shotRate K r h*T = Real.log (1+2*h^2/(r^2*η^2)) := by
      unfold T shotLength
      field_simp
    rw [H,Real.exp_log (by positivity),add_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  have hg : 0 < g := eq.symm ▸ sub_pos.mpr hr
  have hc := mul_le_mul_of_nonneg_left (q.range ht hh hit).2 (show (0:ℝ) ≤ 2 by norm_num)
  obtain ⟨hp,hs⟩ := q.continuous_drives ht
  obtain ⟨fp,fs⟩ := q.spends ht
  obtain ⟨z,iz,hz⟩ := exists_motion (neg_le_self ht.le) g K hp hs
  obtain ⟨hl,hu⟩ := q.errors ht hh hr eq hit sl
  exact ⟨ht,_,_,z,hp,hs,iz,hz,fp.trans_le hc,fs.trans_le hc,
    reset_bound (neg_le_self ht.le) hg hη (by positivity) ((div_le_one hr0).mpr hr.le)
      (q.follows ht g) hl hu iz hz⟩

end
end Chain
