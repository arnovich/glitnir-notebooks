import HalfOrbit.SignBasis
import HalfOrbit.SignChord

/-!
# Adjoint tests with prescribed changes of sign

An intercept suffices for one crossing because H/U increases. For two
crossings use the chord of (H/U,V/U). Multiplication by U restores a
linear combination of solutions with the specified terminal data.
-/

noncomputable section
namespace HalfOrbit
open Set Sign

variable {T s b : ℝ} {A C v : ℝ → ℝ}

/-- The forced solution vanishing to first order at T is positive before T. -/
theorem no_switch (k : Bounds T A C v) :
    ∃ w p : ℝ → ℝ, Adjoint T A C 1 w p ∧ w T = 0 ∧ p T = 0 ∧
      ∀ t ∈ Ico 0 T, 0 < w t := by
  obtain ⟨_,_,U,W,_,u,_,_,uT,wT,pos,_⟩ := pair k
  exact ⟨U,W,u,uT,wT,pos⟩

/-- Subtract the multiple of U making the homogeneous solution vanish at s. -/
theorem one_sign (k : Bounds T A C v) (hs : s ∈ Ico 0 T) :
    ∃ w p : ℝ → ℝ, ∃ d : ℝ, Adjoint T A C d w p ∧ w T = 0 ∧ p T = -1 ∧
      (∀ t ∈ Ico 0 s, w t < 0) ∧ (∀ t ∈ Ioo s T, 0 < w t) := by
  obtain ⟨H,D,U,W,h,u,hT,dT,uT,wT,pos,det⟩ := pair k
  have mono : StrictMonoOn (fun t => H t / U t) (Ico 0 T) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => wedge H D U W t / (U t)^2)
      (convex_Ico 0 T) (quotient_cont h u pos)
    · rw [interior_Ico]
      exact fun _ ht => (quotient_deriv h u pos _ ht).hasDerivWithinAt
    rw [interior_Ico]
    intro t ht
    have hu := Ioo_subset_Ico_self ht
    exact div_pos (det t hu) (pow_pos (pos t hu) _)
  refine ⟨_,_,_,combine h u (H s / U s),by simp [hT,uT],by simp [dT,wT],?_,?_⟩
  · intro t ht
    have hu : t ∈ Ico 0 T := ⟨ht.1,ht.2.trans hs.2⟩
    exact sub_neg.mpr ((div_lt_iff₀ (pos t hu)).mp (mono hu hs ht.2))
  · intro t ht
    have hu : t ∈ Ico 0 T := ⟨hs.1.trans ht.1.le,ht.2⟩
    exact sub_pos.mpr ((lt_div_iff₀ (pos t hu)).mp (mono hs hu ht.1))

/-- The extension of a chord gives a positive, negative, positive test,
normalized to value one at T. -/
theorem two_signs (k : Bounds T A C v) (hs : 0 ≤ s) (hb : b < T) (hsb : s < b) :
    ∃ w p : ℝ → ℝ, ∃ d : ℝ, Adjoint T A C d w p ∧ w T = 1 ∧
      (∀ t ∈ Ico 0 s, 0 < w t) ∧ (∀ t ∈ Ioo s b, w t < 0) ∧
      (∀ t ∈ Ioo b T, 0 < w t) := by
  obtain ⟨H,D,U,W,h,u,hT,dT,uT,_,pos,det⟩ := pair k
  obtain ⟨V,P,m,vT,_⟩ := homogeneous k 1 0 (by norm_num) (by norm_num)
  let R := fun t => wedge V P U W t / wedge H D U W t
  let x := fun t => wedge H D U W t / (U t)^2
  have dx (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 < x t := by
    have hu := Ioo_subset_Ico_self ht
    exact div_pos (det t hu) (pow_pos (pos t hu) _)
  have dy (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun t => V t / U t) (R t * x t) t := by
    have hn : wedge H D U W t ≠ 0 := (det t (Ioo_subset_Ico_self ht)).ne'
    unfold R x
    rw [← mul_div_assoc,div_mul_cancel₀ _ hn]
    exact quotient_deriv m u pos t ht
  obtain ⟨r,d,before,middle,after⟩ := chord hs hb hsb
    (quotient_cont h u pos) (quotient_cont m u pos) (quotient_deriv h u pos)
    dy dx (slope_mono k h u m hT dT vT pos det)
  have recover (t : ℝ) (ht : t ∈ Ico 0 T) :
      V t - r * H t - d * U t = (V t / U t - r * (H t / U t) - d) * U t := by
    have hu := (pos t ht).ne'
    rw [sub_mul,sub_mul,mul_assoc,div_mul_cancel₀ _ hu,div_mul_cancel₀ _ hu]
  refine ⟨_,_,_,combine (combine m h r) u d,by simp [vT,hT,uT],?_,?_,?_⟩
  · intro t ht
    have hu : t ∈ Ico 0 T := ⟨ht.1,ht.2.trans (hsb.trans hb)⟩
    rw [recover t hu]
    exact mul_pos (before t ht) (pos t hu)
  · intro t ht
    have hu : t ∈ Ico 0 T := ⟨hs.trans ht.1.le,ht.2.trans hb⟩
    rw [recover t hu]
    exact mul_neg_of_neg_of_pos (middle t ht) (pos t hu)
  · intro t ht
    have hu : t ∈ Ico 0 T := ⟨hs.trans (hsb.trans ht.1).le,ht.2⟩
    rw [recover t hu]
    exact mul_pos (after t ht) (pos t hu)

end HalfOrbit
