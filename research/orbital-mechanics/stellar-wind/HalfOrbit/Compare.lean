import HalfOrbit.Secant
import HalfOrbit.Observations

/-! The signed pairing converts inequalities along a whole pair of
trajectories into inequalities on three terminal measurements. -/
noncomputable section
namespace HalfOrbit
open Set Real OrbitLoss Wind

variable {T F Q a b c x y z k : ℝ} {q f r R p P θ φ w l : ℝ → ℝ}

def pairing (θ φ r R p P w l : ℝ → ℝ) (k t : ℝ) :=
  w t * (p t-P t) - l t * (r t-R t) + k*(φ t-θ t)

lemma pairing_deriv (n : Newton T θ q r p) (m : Newton T φ f R P)
    (u : Adjoint T (curvature q f r R) (angular r R) k w l)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (pairing θ φ r R p P w l k)
      ((r t)⁻¹*(R t)⁻¹ * (w t * (q t - f t))) t := by
  obtain ⟨step,clock⟩ := secant_eq (u := q t) (v := f t)
    (n.positive _ (Ioo_subset_Icc_self ht)) (m.positive _ (Ioo_subset_Icc_self ht))
  have dh := (((u.dw t ht).mul ((n.dp t ht).sub (m.dp t ht))).sub
    ((u.dp t ht).mul ((n.dr t ht).sub (m.dr t ht)))).add
    (((m.turn.speed t ht).sub (n.turn.speed t ht)).const_mul k)
  convert dh using 1
  · rfl
  simp only [Pi.sub_apply, step, clock]
  unfold curvature angular
  ring

lemma compare (h : 0 ≤ T) (n : Newton T θ q r p) (m : Newton T φ f R P)
    (u : Adjoint T (curvature q f r R) (angular r R) k w l)
    (i : q 0 = f 0) (e : q T = f T)
    (sign : ∀ t ∈ Ioo 0 T, q t ≠ f t → 0 < w t * (q t-f t)) :
    0 ≤ pairing θ φ r R p P w l k T ∧
    (pairing θ φ r R p P w l k T ≤ 0 → EqOn q f (Icc 0 T)) := by
  let G := pairing θ φ r R p P w l k
  have hc : ContinuousOn G (Icc 0 T) :=
    ((u.cw.mul (n.cp.sub m.cp)).sub (u.cp.mul (n.cr.sub m.cr))).add
      ((m.turn.cont.sub n.turn.cont).const_mul k)
  have he : G 0 = 0 := by simp [G,pairing,n.r0,m.r0,n.p0,m.p0,n.turn.start,m.turn.start]
  have hp (t : ℝ) (ht : t ∈ Ioo 0 T) (ne : q t ≠ f t) :
      0 < (r t)⁻¹*(R t)⁻¹ * (w t * (q t - f t)) :=
    mul_pos (mul_pos (inv_pos.mpr (n.positive _ (Ioo_subset_Icc_self ht)))
      (inv_pos.mpr (m.positive _ (Ioo_subset_Icc_self ht)))) (sign t ht ne)
  have hm := rising hc (pairing_deriv n m u) (fun t ht => by
    by_cases ne : q t = f t
    · simp [ne]
    exact (hp t ht ne).le)
  have hl := left_mem_Icc.mpr h
  have hr := right_mem_Icc.mpr h
  refine ⟨he.ge.trans (hm hl hr h),?_⟩
  intro hi t ht
  rcases ht.1.eq_or_lt with h₁|h₁
  · rwa [← h₁]
  rcases ht.2.eq_or_lt with h₂|h₂
  · rwa [h₂]
  by_contra ne
  have hd : HasDerivAt G 0 t := by
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    exact Filter.eventually_of_mem (Icc_mem_nhds h₁ h₂) (fun _ hz =>
      ((hm hz hr hz.2).trans hi).antisymm (he.ge.trans (hm hl hz hz.1)))
  exact (hp t ⟨h₁,h₂⟩ ne).ne (hd.unique (pairing_deriv n m u t ⟨h₁,h₂⟩))

end HalfOrbit
