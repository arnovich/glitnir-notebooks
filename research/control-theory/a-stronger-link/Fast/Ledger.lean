import Fast.Feedback
import Fast.Upper

/-! # Occupations and endpoint amplitudes along the feedback trial -/
namespace Chain.Fast
open Set
noncomputable section

def A (M : ℝ) (z : Amplitudes) (t : ℝ) := (1-z.x t)/M
def B (N : ℝ) (z : Amplitudes) (t : ℝ) := z.y t/N
def scale (g M N : ℝ) := 1+g+M^2+N^2

variable {g K M N δ T t : ℝ} {p s : ℝ → ℝ} {z : Amplitudes}

structure Ledger (g K M N δ a b occ : ℝ) : Prop where
  left : 0 ≤ a
  right : 0 ≤ b
  nonneg : 0 ≤ occ
  total : (1-M*a)^2+occ+(N*b)^2+2*g*(a+b) = 1+δ^2
  balance : |K*(a-b)| ≤ occ/2+scale g M N*(a+b)

private theorem moments {f q : ℝ → ℝ} (ht : 0 ≤ t)
    (h : ∀ x ∈ Icc 0 t, f x = M*q x) :
    cross f q 0 t = M*fluence q 0 t ∧ fluence f 0 t = M^2*fluence q 0 t := by
  unfold cross fluence; constructor <;> rw [← intervalIntegral.integral_const_mul] <;>
    apply intervalIntegral.integral_congr <;> intro x hx <;>
    dsimp only <;> rw [h x (by rwa [uIcc_of_le ht] at hx)] <;> ring

namespace Trial

variable (q : Trial g K M N δ T p s z)
include q

theorem restrict_trial (ht : t ∈ Icc 0 T) : Motion g K p s 0 t z := by
  have H := q.motion
  have sub := Icc_subset_Icc (le_refl 0) ht.2
  exact ⟨fun x hx => (H.input x (sub hx)).mono sub,fun x hx => (H.first x (sub hx)).mono sub,
    fun x hx => (H.second x (sub hx)).mono sub,fun x hx => (H.output x (sub hx)).mono sub⟩

theorem start_value : population z 0 = 1+δ^2 := by
  simp [population,q.start.1,q.start.2.1,q.start.2.2.1,q.start.2.2.2]

theorem bound (hg : 0 < g) (hd : 0 < δ) (hd' : δ ≤ 1) (ht : t ∈ Icc 0 T) :
    population z t ≤ 2 := by
  have h := (q.restrict_trial ht).loss ht.1
  rw [q.start_value] at h
  have a : 0 ≤ fluence z.a 0 t := intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
  have b : 0 ≤ fluence z.b 0 t := intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
  linarith only [h,pow_le_pow_left₀ hd.le hd' 2,mul_nonneg hg.le (add_nonneg a b)]

theorem prices (hm : 0 < M) (hn : 0 < N) (ht : t ∈ Icc 0 T) :
    fluence z.a 0 t = A M z t ∧ fluence z.b 0 t = B N z t ∧
    fluence p 0 t = M^2*A M z t ∧ fluence s 0 t = N^2*B N z t := by
  have sub := Icc_subset_Icc (le_refl 0) ht.2
  obtain ⟨a,u⟩ := moments ht.1 (fun x hx => q.input x (sub hx))
  obtain ⟨b,v⟩ := moments ht.1 (fun x hx => q.output x (sub hx))
  rw [(q.restrict_trial ht).source ht.1 q.cp,q.start.1] at a
  rw [(q.restrict_trial ht).signal ht.1 q.cs,q.start.2.2.2,sub_zero] at b
  have ha : fluence z.a 0 t = A M z t := (eq_div_iff hm.ne').mpr ((mul_comm _ _).trans a.symm)
  have hb : fluence z.b 0 t = B N z t := (eq_div_iff hn.ne').mpr ((mul_comm _ _).trans b.symm)
  exact ⟨ha,hb,u.trans (congrArg _ ha),v.trans (congrArg _ hb)⟩

theorem ledger (hg : 0 < g) (hm : 0 < M) (hn : 0 < N)
    (hd : 0 < δ) (hd' : δ ≤ 1) (ht : t ∈ Icc 0 T) :
    Ledger g K M N δ (A M z t) (B N z t) (occupied z t) := by
  obtain ⟨a,b,c,d⟩ := q.prices hm hn ht
  have ha : 0 ≤ A M z t := a ▸ intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
  have hb : 0 ≤ B N z t := b ▸ intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
  refine ⟨ha,hb,by unfold occupied; positivity,?_,?_⟩
  · have H := (q.restrict_trial ht).loss ht.1
    rw [a,b,q.start_value] at H
    have hx : 1-M*A M z t = z.x t := by unfold A; field_simp; ring
    have hy : N*B N z t = z.y t := mul_div_cancel₀ _ hn.ne'
    rw [hx,hy]
    unfold population at H
    unfold occupied
    linarith only [H]
  · have H := mix ht.1 hg q.cp q.cs (q.restrict_trial ht) q.start.2.2.1
      (fun x hx => (q.bound hg hd hd' (Icc_subset_Icc (le_refl 0) ht.2 hx)).trans (by norm_num))
    rw [a,b,c,d] at H
    unfold scale
    linear_combination H + M^2*hb + N^2*ha

theorem a_rate (hm : 0 < M) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (A M z) ((z.a t)^2) (Icc 0 T) t := by
  refine (((q.motion.input t ht).const_sub 1).div_const M).congr_deriv ?_
  rw [q.input t ht]
  field_simp

theorem b_rate (hn : 0 < N) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (B N z) ((z.b t)^2) (Icc 0 T) t := by
  refine ((q.motion.output t ht).div_const N).congr_deriv ?_
  rw [q.output t ht]
  field_simp

end Trial
end
end Chain.Fast
