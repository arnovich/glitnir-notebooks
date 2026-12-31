import SAIF.Turn

/-! # From slopes to a quadratic bound about the minimum

The acceleration need only be bounded near a stationary point. Further
away we can use direct bounds on the slope itself. The proof compares
the output with two parabolas having the same stationary point.
-/

namespace SAIF
open Set

private theorem compare {a b : ℝ} {f g u v : ℝ → ℝ} (hab : a ≤ b)
    (df : ∀ t ∈ Icc a b, HasDerivWithinAt f (u t) (Icc a b) t)
    (dg : ∀ t ∈ Icc a b, HasDerivWithinAt g (v t) (Icc a b) t)
    (order : ∀ t ∈ Icc a b, v t ≤ u t) : g b - g a ≤ f b - f a := by
  have H := monotoneOn_of_hasDerivWithinAt_nonneg (f := fun t => f t - g t)
    (f' := fun t => u t - v t) (convex_Icc a b)
    (fun t ht => ((df t ht).sub (dg t ht)).continuousWithinAt)
    (fun t ht => ((df t (interior_subset ht)).sub
      (dg t (interior_subset ht))).mono interior_subset)
    (fun t ht => sub_nonneg.mpr (order t (interior_subset ht)))
  linarith only [H (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]

private theorem linear_gap {a b k r : ℝ} {f u : ℝ → ℝ} (hab : a ≤ b)
    (df : ∀ t ∈ Icc a b, HasDerivWithinAt f (u t) (Icc a b) t)
    (order : ∀ t ∈ Icc a b, u t ∈ Icc k r) :
    k*(b-a) ≤ f b - f a ∧ f b - f a ≤ r*(b-a) := by
  have dc (z : ℝ) : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun t => z*t) ((fun _ => z) t) (Icc a b) t := by
    intro t _
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul z).hasDerivWithinAt (s := Icc a b)
  constructor
  · linarith only [compare hab df (dc k) (fun t ht => (order t ht).1)]
  · linarith only [compare hab (dc r) df (fun t ht => (order t ht).2)]

private theorem quadratic_rate (a b k m : ℝ) (t : ℝ) (_ : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => k*(s-m)^2/2) ((fun s => k*(s-m)) t) (Icc a b) t := by
  have H := ((((hasDerivAt_id' t).sub_const m).pow 2).const_mul k).div_const 2
  convert H.hasDerivWithinAt using 1
  norm_num
  ring

/-- Asymmetric curvature bounds reflect a steeper descent than ascent. -/
def Flanks (τ m : ℝ) (X : ℝ → State) : Prop :=
  (∀ a ∈ Icc (τ+3/10) m,
    23/200*(a-m)^2 ≤ X a 1 - X m 1 ∧ X a 1 - X m 1 ≤ 11/20*(a-m)^2) ∧
  (∀ b ∈ Icc m (τ+9/10),
    1/20*(b-m)^2 ≤ X b 1 - X m 1 ∧ X b 1 - X m 1 ≤ 53/200*(b-m)^2)

private theorem from_velocity {τ L m : ℝ} {X : ℝ → State} (hs : solves L τ 100 X)
    (endtime : τ+9/10 ≤ 100) (hm : m ∈ Ioo (τ+1/2) (τ+3/5))
    (left : ∀ t ∈ Icc (τ+3/10) m,
      11/10*(t-m) ≤ field L (X t) 1 ∧ field L (X t) 1 ≤ 23/100*(t-m))
    (right : ∀ t ∈ Icc m (τ+9/10),
      1/10*(t-m) ≤ field L (X t) 1 ∧ field L (X t) 1 ≤ 53/100*(t-m)) :
    Flanks τ m X := by
  let v (t : ℝ) := field L (X t) 1
  have df {a b : ℝ} (sub : Icc a b ⊆ Icc τ 100) :
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => X s 1) (v t) (Icc a b) t :=
    fun t ht => (hasDerivWithinAt_pi.mp (hs t (sub ht)) 1).mono sub
  constructor
  · intro a ha
    have d := df (Icc_subset_Icc (by linarith [ha.1] : τ ≤ a) (by linarith [hm.2] : m ≤ 100))
    have aux := fun t (ht : t ∈ Icc a m) => left t ⟨ha.1.trans ht.1,ht.2⟩
    have lo := compare ha.2 (quadratic_rate a m (23/100) m) d (fun t ht => (aux t ht).2)
    have hi := compare ha.2 d (quadratic_rate a m (11/10) m) (fun t ht => (aux t ht).1)
    constructor <;> linarith only [lo,hi]
  · intro b hb
    have d := df (Icc_subset_Icc (by linarith [hm.1] : τ ≤ m) (hb.2.trans endtime))
    have aux := fun t (ht : t ∈ Icc m b) => right t ⟨ht.1,ht.2.trans hb.2⟩
    have lo := compare hb.1 d (quadratic_rate m b (1/10) m) (fun t ht => (aux t ht).1)
    have hi := compare hb.1 (quadratic_rate m b (53/100) m) d (fun t ht => (aux t ht).2)
    constructor <;> linarith only [lo,hi]

/-- Short overlapping bounds sufficient for a comparison with two
parabolas on each side. All times are relative to the switch. -/
structure Shape (τ L : ℝ) (X : ℝ → State) : Prop where
  falling : field L (X (τ+52/100)) 1 ≤ -7/1000
  rising : 4/1000 ≤ field L (X (τ+6/10)) 1
  left : ∀ t ∈ Icc (τ+3/10) (τ+595/1000), acceleration L (X t) ∈ Icc (23/100:ℝ) (11/10)
  middle : ∀ t ∈ Icc (τ+1/2) (τ+65/100), acceleration L (X t) ∈ Icc (12/100:ℝ) (53/100)
  right : ∀ t ∈ Icc (τ+1/2) (τ+8/10), acceleration L (X t) ∈ Icc (2/100:ℝ) (53/100)
  r₁ : ∀ t ∈ Icc (τ+65/100) (τ+7/10), 18/1000 ≤ field L (X t) 1
  r₂ : ∀ t ∈ Icc (τ+7/10) (τ+75/100), 29/1000 ≤ field L (X t) 1
  r₃ : ∀ t ∈ Icc (τ+75/100) (τ+9/10), field L (X t) 1 ∈ Icc (38/1000:ℝ) (1/10)

theorem around_turn {τ L m : ℝ} {X : ℝ → State} (hs : solves L τ 100 X)
    (endtime : τ+9/10 ≤ 100) (hm : m ∈ Ioo (τ+1/2) (τ+3/5))
    (zero : field L (X m) 1 = 0) (h : Shape τ L X) :
    m ∈ Ioo (τ+52/100) (τ+595/1000) ∧ Flanks τ m X := by
  let v (t : ℝ) := field L (X t) 1
  have dd {a b s r k z : ℝ} (lo : τ ≤ s) (hi : r ≤ 100)
      (acc : ∀ t ∈ Icc s r, acceleration L (X t) ∈ Icc k z)
      (ha : s ≤ a) (hb : b ≤ r) (lt : a ≤ b) :
      k*(b-a) ≤ v b - v a ∧ v b - v a ≤ z*(b-a) := by
    have sub : Icc a b ⊆ Icc τ 100 := Icc_subset_Icc (lo.trans ha) (hb.trans hi)
    exact linear_gap (u := fun t => acceleration L (X t)) lt
      (fun t ht => (rate_deriv hs (sub ht)).mono sub)
      (fun t ht => acc t (Icc_subset_Icc ha hb ht))
  have start : τ+52/100 < m := by
    by_contra! hle
    have step := dd (by linarith) (by linarith) h.middle hm.1.le (by linarith) hle
    unfold v at step
    linarith only [step.1,h.falling,hle,zero]
  have finish : m < τ+595/1000 := by
    have step := dd (b := τ+6/10) (by linarith) (by linarith) h.middle
      hm.1.le (by linarith) (by linarith [hm.2])
    unfold v at step
    linarith only [step.2,h.rising,zero]
  refine ⟨⟨start,finish⟩,from_velocity hs endtime hm ?_ ?_⟩
  · intro t ht
    have step := dd (by linarith) (by linarith) h.left ht.1 finish.le ht.2
    unfold v at step
    constructor <;> linarith only [step.1,step.2,zero]
  · intro t ht
    constructor
    · rcases le_total t (τ+65/100) with near | far
      · have step := dd (by linarith) (by linarith) h.middle hm.1.le near ht.1
        unfold v at step
        linarith only [step.1,ht.1,zero]
      rcases le_total t (τ+7/10) with first | second
      · linarith only [start,first,h.r₁ t ⟨far,first⟩]
      rcases le_total t (τ+75/100) with a | b
      · linarith only [start,a,h.r₂ t ⟨second,a⟩]
      linarith only [start,ht.2,(h.r₃ t ⟨b,ht.2⟩).1]
    · rcases le_total t (τ+8/10) with near | far
      · have step := dd (by linarith) (by linarith) h.right hm.1.le near ht.1
        unfold v at step
        linarith only [step.2,zero]
      linarith only [finish,far,(h.r₃ t ⟨by linarith,ht.2⟩).2]

end SAIF
