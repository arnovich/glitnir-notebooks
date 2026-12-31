import PeriodicFlow.BandFlux
import PeriodicFlow.OrderLift
import PeriodicFlow.OrderTools

/-! Each heat solve leaves one cross term as its full residual. -/
noncomputable section
namespace PeriodicFlow

def orderAmp (a b : ℝ) : ℕ → ℝ
  | 0 => |b|
  | r+1 => |a| * orderAmp a b r / ((r:ℝ)+1)

def orderSize (a b : ℝ) : ℕ → ℝ
  | 0 => 0
  | r+1 => orderSize a b r + orderAmp a b (r+1)

theorem order_amp_pos (a b : ℝ) (r : ℕ) : 0 ≤ orderAmp a b r := by
  induction r with
  | zero => exact abs_nonneg _
  | succ r ih => rw [orderAmp]; positivity

theorem order_size_pos (a b : ℝ) (r : ℕ) : 0 ≤ orderSize a b r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact add_nonneg ih (order_amp_pos a b _)

def orderPath (a : ℝ) (w : ℝ → Spectrum) (t : ℝ) :=
  Real.exp (-t) • axisWave 0 1 1 a + w t

def orderDefect (a : ℝ) (w g : ℝ → Spectrum) (t : ℝ) :=
  residualDefect (orderPath a w t) (g t)

structure OrderState (S : Finset RefGrid) (a b : ℝ) (r : ℕ) (w g : ℝ → Spectrum) : Prop where
  trial : FiniteTrial S w g
  init : w 0 = axisWave 1 2 1 b
  vertical : ∀ t, Vertical (w t)
  size : ∀ t : ℝ, 0 ≤ t → mass (velocity frequency (w t)) ≤
    (|b| + orderSize a b r * (1-Real.exp (-t))) * Real.exp (-t)
  shape : ∀ t, Vertical (orderDefect a w g t)
  defect : ∀ t : ℝ, 0 ≤ t → mass (velocity frequency (orderDefect a w g t)) ≤
    |a| * orderAmp a b r * Real.exp (-t)^2 * (1-Real.exp (-t))^r

variable {S : Finset RefGrid} {w g z : ℝ → Spectrum} {a b : ℝ} {r : ℕ}

private theorem vertical_scale {u : Spectrum} (hu : Vertical u) (x : ℝ) : Vertical (x • u) := by
  intro k hk
  obtain ⟨hy,hz,h0,h1⟩ := hu k (fun h => hk (by simp [h]))
  exact ⟨hy,hz,by simp [PiLp.smul_apply,h0],by simp [PiLp.smul_apply,h1]⟩

private theorem vertical_plus {u v : Spectrum} (hu : Vertical u) (hv : Vertical v) :
    Vertical (u+v) := by
  intro k hk
  rw [Pi.add_apply] at hk ⊢
  by_cases h : u k = 0
  · rw [h,zero_add] at hk ⊢
    exact hv k hk
  obtain ⟨hy,hz,h0,h1⟩ := hu k h
  by_cases he : v k = 0
  · rw [he,add_zero]
    exact hu k h
  obtain ⟨_,_,g0,g1⟩ := hv k he
  exact ⟨hy,hz,by simp [h0,g0],by simp [h1,g1]⟩

private theorem vertical_lift (shape : ∀ t, Vertical (z t))
    (cont : ∀ k, Continuous (fun t => z t k)) (t : ℝ) : Vertical (orderLift z t) := by
  intro k hk
  have some : ∃ s, z s k ≠ 0 := by
    by_contra! h
    exact hk (by simp [orderLift, h])
  obtain ⟨s,hs⟩ := some
  obtain ⟨hy,hz,_,_⟩ := shape s k hs
  refine ⟨hy,hz,order_component cont ?_ t,order_component cont ?_ t⟩
  · intro j
    by_cases h : z j k = 0
    · simp [h]
    exact (shape j k h).2.2.1
  intro j
  by_cases h : z j k = 0
  · simp [h]
  exact (shape j k h).2.2.2

theorem order_trial_path (tr : FiniteTrial S w g) (a : ℝ) :
    FiniteTrial ({axisKey 0 1, axisKey 0 (-1)} ∪ S) (orderPath a w) g := by
  have h := (axis_trial 0 1 a).combine tr
  rw [show (fun _ : ℝ => (0 : Spectrum)) = 0 by rfl, zero_add] at h
  exact h

private theorem off_shear (a : ℝ) :
    ∀ k ∉ ({axisKey 0 1, axisKey 0 (-1)} : Finset RefGrid), axisWave 0 1 1 a k = 0 := by
  intro k hk
  simpa using (axis_trial 0 1 a).support 0 k hk

private theorem order_error (tr : FiniteTrial S w g) (vert : ∀ t, Vertical (w t)) (a t : ℝ) :
    orderDefect a w g t =
      Real.exp (-t) • drivenCross (axisWave 0 1 1 a) (w t) - g t := by
  have mix := mixed_flux (velocity_series (off_shear a)) (velocity_series (tr.support t))
    (Real.exp (-t)) 1
  rw [one_smul, shear_flux_zero, (vert t).flux_zero, smul_zero, smul_zero, zero_add,
    add_zero, mul_one] at mix
  rw [orderDefect, residualDefect, orderPath, order_vel_add, order_vel_scale, mix]
  rfl

theorem OrderState.next (prev : OrderState S a b r w g) :
    ∃ (T : Finset RefGrid) (v f : ℝ → Spectrum), OrderState T a b (r+1) v f := by
  let E := orderDefect a w g
  let Z := orderLift E
  have full := order_trial_path prev.trial a
  have cont : ∀ k, Continuous (fun t => E t k) := full.continuous_defect
  have tr : FiniteTrial (sumSupport ({axisKey 0 1, axisKey 0 (-1)} ∪ S)) Z E :=
    order_trial full.defect_zero cont
  have vz : ∀ t, Vertical (Z t) := vertical_lift prev.shape cont
  have vert : ∀ t, Vertical ((w + Z) t) := fun t => vertical_plus (prev.vertical t) (vz t)
  have both := prev.trial.combine tr
  have err (t : ℝ) : orderDefect a (w+Z) (g+E) t =
      Real.exp (-t) • drivenCross (axisWave 0 1 1 a) (Z t) := by
    rw [order_error both vert, Pi.add_apply, Pi.add_apply,
      order_cross_add (off_shear a) (prev.trial.support t) (tr.support t), smul_add]
    change _ - (g t + orderDefect a w g t) = _
    rw [order_error prev.trial prev.vertical]
    abel
  have bound (t : ℝ) (ht : 0 ≤ t) : mass (velocity frequency (Z t)) ≤
      orderAmp a b (r+1) * Real.exp (-t) * (1-Real.exp (-t))^(r+1) :=
    order_mass full.defect_zero cont (mul_nonneg (abs_nonneg _) (order_amp_pos _ _ _))
      prev.defect t ht
  refine ⟨_,w+Z,g+E,both,?_,vert,?_,?_,?_⟩
  · rw [Pi.add_apply, prev.init, show Z 0 = 0 from order_zero E, add_zero]
  · intro t ht
    have pos := order_amp_pos a b (r+1)
    have hq : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have cap : (1-Real.exp (-t))^(r+1) ≤ 1-Real.exp (-t) :=
      pow_le_of_le_one hq (by have := Real.exp_pos (-t); linarith) (by omega)
    refine (order_vel_bound prev.trial tr t).trans
      ((add_le_add (prev.size t ht) (bound t ht)).trans ?_)
    rw [orderSize]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left cap (by positivity))).trans_eq (by ring)
  · intro t
    rw [err]
    exact vertical_scale ((vz t).cross a) _
  intro t ht
  rw [err, order_vel_scale, mass_scale _ (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (((vz t).bound a (tr.support t)).trans
    (mul_le_mul_of_nonneg_left (bound t ht) (abs_nonneg a))) (Real.exp_pos _).le).trans_eq ?_
  ring

theorem order_state (a b : ℝ) (r : ℕ) :
    ∃ (S : Finset RefGrid) (w g : ℝ → Spectrum), OrderState S a b r w g := by
  induction r with
  | succ r ih =>
    obtain ⟨_,_,_,prev⟩ := ih
    exact prev.next
  | zero =>
    have tr := axis_trial 1 2 b
    have vert (t : ℝ) := vertical_scale (vertical_axis b) (Real.exp (-t))
    refine ⟨_,_,_,tr,by simp,vert,?_,?_,?_⟩
    · intro t _
      rw [order_vel_scale, unit_velocity, mass_scale _ (Real.exp_pos _).le]
      simpa [orderSize, mul_comm] using
        mul_le_mul_of_nonneg_left (axis_size 1 2 1 b) (Real.exp_pos (-t)).le
    · intro t
      rw [order_error tr vert, sub_zero]
      exact vertical_scale ((vert t).cross a) _
    intro t _
    rw [order_error tr vert, sub_zero, order_vel_scale, mass_scale _ (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left ((vert t).bound a (tr.support t))
      (Real.exp_pos _).le).trans ?_
    rw [order_vel_scale, unit_velocity, mass_scale _ (Real.exp_pos _).le, orderAmp, pow_zero]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (axis_size 1 2 1 b) (Real.exp_pos _).le)
      (abs_nonneg _)) (Real.exp_pos _).le).trans_eq ?_
    ring

end PeriodicFlow
