import Transfer.Chain

/-! # Three integral measurements

The total loss, the population to the right of the middle link and the last
amplitude determine three integral identities. Any two solutions driven by
the same waveforms have a difference obeying the same loss identity. -/
namespace Chain
open Set MeasureTheory
noncomputable section

variable {l r g K : ℝ} {p s : ℝ → ℝ} {z w : Amplitudes}

def population (z : Amplitudes) (t : ℝ) : ℝ :=
  (z.x t)^2 + (z.a t)^2 + (z.b t)^2 + (z.y t)^2

def right (z : Amplitudes) (t : ℝ) : ℝ := (z.b t)^2 + (z.y t)^2

def cross (a b : ℝ → ℝ) (l r : ℝ) : ℝ := ∫ t in l..r, a t*b t

theorem Motion.a_cont (h : Motion g K p s l r z) : ContinuousOn z.a (Icc l r) :=
  fun t ht => (h.first t ht).continuousWithinAt

theorem Motion.b_cont (h : Motion g K p s l r z) : ContinuousOn z.b (Icc l r) :=
  fun t ht => (h.second t ht).continuousWithinAt

private theorem integrate {f d : ℝ → ℝ} (hlr : l ≤ r)
    (h : ∀ t ∈ Icc l r, HasDerivWithinAt f (d t) (Icc l r) t)
    (hc : ContinuousOn d (Icc l r)) :
    (∫ t in l..r, d t) = f r - f l :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr
    (fun t ht => (h t ht).continuousWithinAt)
    (fun t ht => (h t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hc.intervalIntegrable_of_Icc hlr)

private theorem loss_rate (h : Motion g K p s l r z) : ∀ t ∈ Icc l r, HasDerivWithinAt (population z)
      ((-2*g)*((z.a t)^2 + (z.b t)^2)) (Icc l r) t := by
    intro t ht
    refine (((((h.input t ht).pow 2).add ((h.first t ht).pow 2)).add
      ((h.second t ht).pow 2)).add ((h.output t ht).pow 2)).congr_deriv ?_
    ring

/-- Only population occupying the two intermediate levels is lost. -/
theorem Motion.loss (h : Motion g K p s l r z) (hlr : l ≤ r) :
    population z r + 2*g*(fluence z.a l r + fluence z.b l r) = population z l := by
  have H := integrate hlr (loss_rate h) (continuousOn_const.mul ((h.a_cont.pow 2).add (h.b_cont.pow 2)))
  have ia : IntervalIntegrable (fun t => (z.a t)^2) volume l r :=
    (h.a_cont.pow 2).intervalIntegrable_of_Icc hlr
  have ib : IntervalIntegrable (fun t => (z.b t)^2) volume l r :=
    (h.b_cont.pow 2).intervalIntegrable_of_Icc hlr
  have split : (∫ t in l..r, (z.a t)^2 + (z.b t)^2) = fluence z.a l r + fluence z.b l r :=
    intervalIntegral.integral_add ia ib
  rw [intervalIntegral.integral_const_mul, split] at H
  rw [neg_mul, neg_mul, neg_eq_iff_eq_neg, neg_sub] at H
  rw [H, add_sub_cancel]

/-- Every gain on the right crosses the fixed middle coupling. -/
theorem Motion.flow (h : Motion g K p s l r z) (hlr : l ≤ r) :
    right z r - right z l = (2*K)*cross z.a z.b l r - (2*g)*fluence z.b l r := by
  have hd : ∀ t ∈ Icc l r, HasDerivWithinAt (right z)
      ((2*K)*(z.a t*z.b t) - (2*g)*(z.b t)^2) (Icc l r) t := by
    intro t ht
    refine (((h.second t ht).pow 2).add ((h.output t ht).pow 2)).congr_deriv ?_
    ring
  have hc := (continuousOn_const (c := 2*K)).mul (h.a_cont.mul h.b_cont)
  have hc' := (continuousOn_const (c := 2*g)).mul (h.b_cont.pow 2)
  rw [← integrate hlr hd (hc.sub hc'), intervalIntegral.integral_sub
    (f := fun t => (2*K)*(z.a t*z.b t)) (g := fun t => (2*g)*(z.b t)^2)
    (hc.intervalIntegrable_of_Icc hlr) (hc'.intervalIntegrable_of_Icc hlr),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

theorem Motion.signal (h : Motion g K p s l r z) (hlr : l ≤ r) (hs : Continuous s) :
    cross s z.b l r = z.y r - z.y l :=
  integrate hlr h.output (hs.continuousOn.mul h.b_cont)

/-- A second pulse with the same drives need only differ in its initialization. -/
def difference (z w : Amplitudes) : Amplitudes :=
  ⟨z.x-w.x,z.a-w.a,z.b-w.b,z.y-w.y⟩

theorem Motion.diff (hz : Motion g K p s l r z) (hw : Motion g K p s l r w) :
    Motion g K p s l r (difference z w) := by
  constructor
  · intro t ht
    exact ((hz.input t ht).sub (hw.input t ht)).congr_deriv (by simp [difference]; ring)
  · intro t ht
    exact ((hz.first t ht).sub (hw.first t ht)).congr_deriv (by simp [difference]; ring)
  · intro t ht
    exact ((hz.second t ht).sub (hw.second t ht)).congr_deriv (by simp [difference]; ring)
  · intro t ht
    exact ((hz.output t ht).sub (hw.output t ht)).congr_deriv (by simp [difference]; ring)

theorem Motion.contracts (hz : Motion g K p s l r z) (hw : Motion g K p s l r w)
    (hlr : l ≤ r) (hg : 0 ≤ g) : population (difference z w) r ≤ population (difference z w) l := by
  have h := (hz.diff hw).loss hlr
  rw [← h]
  apply le_add_of_nonneg_right
  apply mul_nonneg (by positivity)
  exact add_nonneg (intervalIntegral.integral_nonneg hlr fun _ _ => sq_nonneg _)
    (intervalIntegral.integral_nonneg hlr fun _ _ => sq_nonneg _)

theorem agrees (hz : Motion g K p s l r z) (hw : Motion g K p s l r w)
    (iz : Prepared z l) (iw : Prepared w l) (hg : 0 ≤ g) (t : ℝ) (ht : t ∈ Icc l r) :
    z.x t = w.x t ∧ z.a t = w.a t ∧ z.b t = w.b t ∧ z.y t = w.y t := by
  have takePrefix {v} (h : Motion g K p s l r v) : Motion g K p s l t v :=
    let sub := Icc_subset_Icc (le_refl l) ht.2
    ⟨fun x hx => (h.input x (sub hx)).mono sub, fun x hx => (h.first x (sub hx)).mono sub,
      fun x hx => (h.second x (sub hx)).mono sub, fun x hx => (h.output x (sub hx)).mono sub⟩
  have h := (takePrefix hz).contracts (takePrefix hw) ht.1 hg
  rcases iz with ⟨h₁,h₂,h₃,h₄⟩
  rcases iw with ⟨h₅,h₆,h₇,h₈⟩
  simp only [population,difference,Pi.sub_apply,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈] at h
  refine ⟨?_,?_,?_,?_⟩ <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;>
    apply le_antisymm _ (sq_nonneg _) <;>
    linarith [sq_nonneg (z.x t - w.x t), sq_nonneg (z.a t - w.a t),
      sq_nonneg (z.b t - w.b t), sq_nonneg (z.y t - w.y t)]

end
end Chain
