import SilentMove.Resonance

/-! # Interpolation at fixed distance and deadline

A convex mixture of speeds need not be a sequence of full-speed bursts.
It is an admissible command. Both final quadratures are affine, so the
squared amplitude traverses every intermediate value. -/
noncomputable section
namespace SilentMove
open Real MeasureTheory Set

def residuals (n : ℕ) (D T : ℝ) :=
  {z : ℝ | ∃ u, Command T u ∧ Quiet n u ∧ distance u = D ∧ residual u n = z}

def mix (u v : ℝ → ℝ) (r t : ℝ) := (1-r)*u t + r*v t

variable {u v : ℝ → ℝ} {D T : ℝ} {n : ℕ}

theorem mix_ok (hu : Command T u) (hv : Command T v) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    Command T (mix u v r) := by
  refine ⟨(hu.integrable.const_mul _).add (hv.integrable.const_mul _),?_,?_⟩
  · intro t ht
    have h := hu.bounded t ht
    have k := hv.bounded t ht
    have hk := sub_nonneg.mpr hr.2
    exact ⟨add_nonneg (mul_nonneg hk h.1) (mul_nonneg hr.1 k.1),
      (add_le_add (mul_le_mul_of_nonneg_left h.2 hk) (mul_le_mul_of_nonneg_left k.2 hr.1)).trans
        (by linarith)⟩
  · intro t ht he
    simp [mix,hu.idle t ht he,hv.idle t ht he]

theorem mix_distance (hu : IntegrableSpeed u) (hv : IntegrableSpeed v)
    (du : distance u = D) (dv : distance v = D) (r : ℝ) :
    distance (mix u v r) = D := by
  unfold mix distance
  rw [intervalIntegral.integral_add (hu.const_mul _) (hv.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold distance at du dv
  rw [du,dv]
  ring

theorem mix_moment (hu : IntegrableSpeed u) (hv : IntegrableSpeed v) (r : ℝ)
    {w : ℝ → ℝ} (hw : Continuous w) :
    (∫ t in (0:ℝ)..turn, mix u v r t*w t) =
      (1-r)*(∫ t in (0:ℝ)..turn, u t*w t) + r*(∫ t in (0:ℝ)..turn, v t*w t) := by
  have he : (fun t => mix u v r t*w t) = fun t => (1-r)*(u t*w t) + r*(v t*w t) := by
    funext t
    rw [mix,add_mul,mul_assoc,mul_assoc]
  rw [he,intervalIntegral.integral_add ((hu.mul_continuousOn hw.continuousOn).const_mul _)
    ((hv.mul_continuousOn hw.continuousOn).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem mix_C (hu : IntegrableSpeed u) (hv : IntegrableSpeed v) (r : ℝ) (j : ℕ) :
    C (mix u v r) j = (1-r)*C u j+r*C v j :=
  mix_moment hu hv r (w := fun t => cos (j*t)) (by fun_prop)

theorem mix_S (hu : IntegrableSpeed u) (hv : IntegrableSpeed v) (r : ℝ) (j : ℕ) :
    S (mix u v r) j = (1-r)*S u j+r*S v j :=
  mix_moment hu hv r (w := fun t => sin (j*t)) (by fun_prop)

theorem interval_filled {x y : ℝ} (hx : x ∈ residuals n D T) (hy : y ∈ residuals n D T) :
    Icc x y ⊆ residuals n D T := by
  obtain ⟨u,hu,hqu,du,rfl⟩ := hx
  obtain ⟨v,hv,hqv,dv,rfl⟩ := hy
  let f (r : ℝ) := residual (mix u v r) n
  have hc : Continuous f := by
    unfold f residual
    simp_rw [mix_C hu.integrable hv.integrable,mix_S hu.integrable hv.integrable]
    fun_prop
  have h₀ : f 0 = residual u n := by simp [f,show mix u v 0 = u by ext; simp [mix]]
  have h₁ : f 1 = residual v n := by simp [f,show mix u v 1 = v by ext; simp [mix]]
  have hi := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
  rw [h₀,h₁] at hi
  intro z hz
  obtain ⟨r,hr,he⟩ := hi hz
  have hm := mix_ok hu hv hr
  refine ⟨_,hm,(quiet_iff hm.integrable).mpr ?_,mix_distance hu.integrable hv.integrable du dv r,he⟩
  intro j hj hjn
  obtain ⟨h₁,h₂⟩ := (quiet_iff hu.integrable).mp hqu j hj hjn
  obtain ⟨h₃,h₄⟩ := (quiet_iff hv.integrable).mp hqv j hj hjn
  simp [mix_C hu.integrable hv.integrable,mix_S hu.integrable hv.integrable,h₁,h₂,h₃,h₄]

end SilentMove
