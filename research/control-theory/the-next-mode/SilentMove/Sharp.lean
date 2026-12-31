import SilentMove.Deficit

/-! # The speed limit and all equality cases -/
noncomputable section
namespace SilentMove
open Real MeasureTheory Set

variable {u : ℝ → ℝ} {a D T : ℝ} {n : ℕ}

theorem weight_ne (hn : 0 < n) (ha : 0 < a) (hp : (n:ℝ)*a < π) :
    ∀ᵐ t : ℝ, weight n a t ≠ 0 := by
  let L (k : ℤ) := (2*(k:ℝ)*π+n*a)/n
  let R (k : ℤ) := (2*(k:ℝ)*π-n*a)/n
  have hc : (range L ∪ range R).Countable := (countable_range L).union (countable_range R)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hlt : a < π := by nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  rw [ae_iff]
  apply measure_mono_null _ (hc.measure_zero volume)
  intro t ht
  have hz : weight n a t = 0 := not_ne_iff.mp ht
  have he := factor hn a t
  rw [hz,mul_zero,eq_comm] at he
  have hcos := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (sin_pos_of_pos_of_lt_pi ha hlt).ne')
  rcases cos_eq_cos_iff.mp hcos with ⟨k,h|h⟩
  · exact Or.inl ⟨k, by unfold L; rw [← h,mul_div_cancel_left₀ _ hn'.ne']⟩
  · exact Or.inr ⟨k, by unfold R; rw [← h,mul_div_cancel_left₀ _ hn'.ne']⟩

/-- Fewer than one period and positive distance give a unique fastest command
up to a set of instants of measure zero. -/
theorem rigidity (hn : 0 < n) (ha : 0 < a) (hp : (n:ℝ)*a < π)
    (hu : Command (duration a) u) (hq : Quiet n u)
    (he : distance u = turn - 2*(n*a)) :
    u =ᵐ[volume.restrict (Icc 0 turn)] comb n (n*a) := by
  have h := deficit hn ha hp hu
  rw [he, silent_leakage hu.integrable hq,sub_self,mul_zero,sub_zero,
    intervalIntegral.integral_of_le two_pi_pos.le] at h
  have nn : 0 ≤ᵐ[volume.restrict (Ioc 0 turn)] penalty n a u :=
    Filter.Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae nn (penalty_int hn hp hu).1).mp h
  rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume))]
  filter_upwards [hz, ae_restrict_of_ae (weight_ne hn ha hp)] with t ht hw
  change |comb n (n*a) t - u t| * |weight n a t| = 0 at ht
  exact (sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (abs_ne_zero.mpr hw)))).symm

theorem Command.widen {T' : ℝ} (hu : Command T u) (h : T ≤ T') : Command T' u := by
  refine ⟨hu.integrable,hu.bounded,?_⟩
  intro t ht ho
  exact hu.idle t ht fun hm => ho ⟨by linarith [hm.1],by linarith [hm.2]⟩

theorem short_limit (hn : 0 < n) (ha : 0 < a) (hp : (n:ℝ)*a < π)
    (hu : Command (duration a) u) (hq : Quiet n u) :
    distance u ≤ turn - 2*(n*a) := by
  have h := intervalIntegral.integral_nonneg (μ := volume) (f := penalty n a u) two_pi_pos.le
    (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [deficit hn ha hp hu,silent_leakage hu.integrable hq,sub_zero] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (sin_pos_of_pos_of_lt_pi (by positivity) hp))

/-- Uniform bound, also valid for short windows where motion is impossible. -/
theorem distance_limit (hn : 0 < n)
    (hu : Command T u) (hq : Quiet n u) :
    distance u ≤ max 0 (turn - n*(turn-T)) := by
  have hcap : distance u ≤ turn := by
    have := intervalIntegral.integral_mono_on two_pi_pos.le hu.integrable
      (intervalIntegrable_const (c := (1:ℝ))) (fun t ht => (hu.bounded t ht).2)
    simpa [distance] using this
  by_contra! h
  obtain ⟨v,hv,hv'⟩ := exists_between h
  have hv₀ := (max_lt_iff.mp hv).1
  have hv₁ := (max_lt_iff.mp hv).2
  let a := (turn - v)/(2*n)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have eh : 2*((n:ℝ)*a) = turn - v := by unfold a; field_simp
  have ha : 0 < a := div_pos (sub_pos.mpr (hv'.trans_le hcap)) (by positivity)
  have hs : T ≤ duration a := by
    unfold duration
    nlinarith
  have hp : (n:ℝ)*a < π := by unfold turn at eh; linarith
  linarith [short_limit hn ha hp (hu.widen hs) hq]

/-- For D from 0 to a full period, the pulse train covers exactly D. -/
theorem attainment (hn : 0 < n) (hD : 0 ≤ D) (hm : D ≤ turn) :
    Command (turn - (turn-D)/n) (comb n ((turn-D)/2)) ∧
    Quiet n (comb n ((turn-D)/2)) ∧ distance (comb n ((turn-D)/2)) = D := by
  have hl : 0 ≤ (turn-D)/2 := by linarith
  have hr : (turn-D)/2 ≤ π := by unfold turn; linarith
  refine ⟨?_,comb_quiet hn hr,?_⟩
  · have h := comb_admitted hn hr
    rw [show 2*((turn-D)/2) = turn-D by ring] at h
    exact h
  · rw [comb_distance hn hl hr]
    ring

/-- Exact feasibility in one period. The command may use less than its window. -/
theorem minimum_time (hn : 0 < n) (hD : 0 < D) (hm : D ≤ turn) (T : ℝ) :
    (∃ u, Command T u ∧ Quiet n u ∧ distance u = D) ↔ turn - (turn-D)/n ≤ T := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  constructor
  · rintro ⟨u,hu,hq,he⟩
    have h := distance_limit hn hu hq
    rw [he, le_max_iff] at h
    have hd := h.resolve_left hD.not_ge
    rw [sub_le_comm, le_div_iff₀ hn']
    linarith
  · intro h
    obtain ⟨hu,hq,he⟩ := attainment hn hD.le hm
    exact ⟨_,hu.widen h,hq,he⟩

end SilentMove
