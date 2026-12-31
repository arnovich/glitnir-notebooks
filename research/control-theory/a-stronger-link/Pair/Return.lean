import Pair.Barrier

/-! # Shooting to a fixed return value

The target R(T)=r lies between the results of two finite experiments.
At a shot that hits this target, a mean-value estimate forces
D(T) close to h. The shot can depend on T. -/
namespace Chain.Shoot
open Set
noncomputable section

variable {K T r h v : ℝ} {w : ℝ → Point}

theorem hit_target (ht : 0 < T) (hh : 0 < h) (hr : h < r) (hk : r < K) :
    ∃ v ∈ Icc 0 r, ∃ w, Shot K T r h v w ∧ w T 0 = r := by
  obtain ⟨w,H,hc⟩ := family K r h ht
  have hr0 := (hh.trans hr).le
  have hT := right_mem_Icc.mpr ht.le
  have lo : w 0 T 0 ≤ r := by
    have q := H _ (left_mem_Icc.mpr hr0)
    have h₁ := q.travel hT
    have h₂ := q.sphere T (right_mem_Icc.mpr (neg_le_self ht.le))
    unfold radius at h₂
    by_contra! h
    have h₃ : r < w 0 T 1 := by linarith only [h,h₁]
    nlinarith only [h₂,hh,hr,h,h₃,sq_nonneg (w 0 T 2),sq_nonneg (w 0 T 3)]
  have hi := (H _ (right_mem_Icc.mpr hr0)).right_of_seed hk.le hT
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc hr0 hc (show r ∈ Icc _ _ from ⟨lo,hi⟩)
  exact ⟨v,hv,w v,H _ hv,he⟩

/-- A scalar estimate from the distance to the equal-drive plane. -/
private theorem compare {R C E : ℝ} (hr : 0 < r) (hk : r < K) (hR : R ∈ Icc 0 K)
    (hf : (K-r)^2 ≤ (K-R)^2+2*E^2) :
    (K-r)*(R^2-r^2) ≤ 2*(K+r)*(C^2+E^2) := by
  have hK := hr.trans hk
  rcases le_total R r with a | a
  · have hn := sub_nonpos.mpr (pow_le_pow_left₀ hR.1 a 2)
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk.le) hn).trans (by positivity)
  have he : (K-r)*(R-r) ≤ 2*E^2 := by
    linear_combination hf + mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr hR.2)
  calc
    _ = (R+r)*((K-r)*(R-r)) := by ring
    _ ≤ (K+r)*((K-r)*(R-r)) := mul_le_mul_of_nonneg_right
      (add_le_add_left hR.2 r) (mul_nonneg (sub_nonneg.mpr hk.le) (sub_nonneg.mpr a))
    _ ≤ _ := by linear_combination (K+r) * he + 2*(K+r) * sq_nonneg C

namespace Shot

theorem finish (q : Shot K T r h v w) (ht : 0 < T) (hit : w T 0 = r) :
    (w T 1)^2+(w T 2)^2+(w T 3)^2 = h^2 := by
  have H := q.sphere T (right_mem_Icc.mpr (neg_le_self ht.le))
  rw [radius,hit] at H
  linarith only [H]

theorem range (q : Shot K T r h v w) (ht : 0 < T) (hh : 0 < h) (hit : w T 0 = r) :
    w T 1 ∈ Icc 0 h := by
  refine ⟨q.d_nonneg (right_mem_Icc.mpr ht.le), ?_⟩
  nlinarith only [q.finish ht hit,hh,sq_nonneg (w T 2),sq_nonneg (w T 3)]

private theorem average (q : Shot K T r h v w) (ht : 0 < T) :
    ∃ t ∈ Icc 0 T, ((w t 2)^2+(w t 3)^2)*T = w T 1 := by
  have sub : Icc 0 T ⊆ Icc (-T) T := Icc_subset_Icc (neg_nonpos.mpr ht.le) le_rfl
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => w t 1) ((w t 2)^2+(w t 3)^2)
      (Icc 0 T) t := fun t h => hasDerivWithinAt_pi.mp ((q.orbit t (sub h)).mono sub) 1
  obtain ⟨t,h,e⟩ := exists_hasDerivAt_eq_slope (fun t => w t 1)
    (fun t => (w t 2)^2+(w t 3)^2) ht (fun t h => (hd t h).continuousWithinAt)
    (fun t h => (hd t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2))
  simp [q.center,seed] at e
  exact ⟨t,Ioo_subset_Icc_self h,(eq_div_iff ht.ne').mp e⟩

/-- The derivative controls all remaining displacement to h, at every earlier time. -/
theorem instant (q : Shot K T r h v w) (ht : 0 < T) (hh : 0 < h)
    (hr : h < r) (hk : r < K) (hv : v ∈ Icc 0 r) (hit : w T 0 = r)
    {t : ℝ} (ht' : t ∈ Icc 0 T) :
    (K-r)*(h^2-(w t 1)^2) ≤ (3*K+r)*((w t 2)^2+(w t 3)^2) := by
  have hr0 := hh.trans hr
  have hK := hr0.trans hk
  have hT := right_mem_Icc.mpr ht.le
  have H := q.inward ht' hT ht'.2
  simp only [hit] at H
  have hR : w t 0 ∈ Icc 0 K :=
    ⟨hv.1.trans (q.right_of_seed (hv.2.trans hk.le) ht'),q.stays_below hK hk hv.2 hit ht'⟩
  have c := compare (C := w t 2) (E := w t 3) hr0 hk hR (by
    linarith only [H,sq_nonneg (w T 3)])
  have rad := q.sphere t ⟨(neg_nonpos.mpr ht.le).trans ht'.1,ht'.2⟩
  unfold radius at rad
  linear_combination c - (K-r) * rad

/-- A quantitative bound independent of the chosen midpoint. -/
theorem slack (q : Shot K T r h v w) (ht : 0 < T) (hh : 0 < h)
    (hr : h < r) (hk : r < K) (hv : v ∈ Icc 0 r) (hit : w T 0 = r) :
    (K-r)*(h^2-(w T 1)^2)*T ≤ (3*K+r)*h := by
  obtain ⟨t,ht',he⟩ := q.average ht
  have hr0 := hh.trans hr
  have hK := hr0.trans hk
  have hT := right_mem_Icc.mpr ht.le
  have d := pow_le_pow_left₀ (q.d_nonneg ht') (q.d_mono ht' hT ht'.2) 2
  have hkr := sub_pos.mpr hk
  have c := q.instant ht hh hr hk hv hit ht'
  calc
    _ ≤ (3*K+r)*((w t 2)^2+(w t 3)^2)*T := by
      apply mul_le_mul_of_nonneg_right _ ht.le
      linear_combination c + (K-r) * d
    _ ≤ _ := by
      rw [mul_assoc,he]
      exact mul_le_mul_of_nonneg_left (q.range ht hh hit).2 (by positivity)

end Shot
end
end Chain.Shoot
