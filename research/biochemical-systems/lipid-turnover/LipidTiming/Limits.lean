import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import LipidTiming.Basis

/-! # Necessary comparisons for a bound on disparity

Divide each row by cumulative retention, equivalently multiplying
earlier rows by their remaining weight up to a common scale.
This makes each feature nondecreasing. Its two increases over any
gap remain within the same factor D. Comparing two such gaps removes
the unknown fixed responses for that feature.
-/

namespace LipidTiming

variable {ι κ : Type*}

/-- Pick a subpanel without changing the observation times. -/
def pullback (e : κ → ι) (m : ℕ → Row ι) (t : ℕ) : Row κ :=
  ⟨fun i => (m t).pe (e i), fun i => (m t).pg (e i)⟩

/-- Drop the second label, 14:0/17:1. -/
def dropOne (i : Fin 9) : Fin 10 := (1 : Fin 10).succAbove i

/-- The five labels built entirely from 16:0, 16:1 and 18:1. -/
def five : Fin 5 → Fin 10 := ![3, 4, 6, 7, 9]

namespace Limits

variable {k D : ℝ} {a b : ι → ℝ} {x y z w : Row ι}
variable {p q r s u v f g : ℝ}

/-- Necessary endpoint bounds for one gap. The PE and PG row multipliers
are p and q at the start, r and s at the end. Each lower endpoint is at
most D times the opposite upper endpoint after correcting for responses. -/
structure Gap (k D : ℝ) (a b : ι → ℝ) (x y : Row ι) (p q r s : ℝ) : Prop where
  nonneg : 0 ≤ D
  positive : ∀ i, 0 < a i ∧ 0 < b i
  pe : ∀ i, p * x.pe i ≤ k * (r * y.pe i)
  pg : ∀ i, q * x.pg i ≤ k * (s * y.pg i)
  lower : ∀ i, b i * (r * y.pe i - k * (p * x.pe i)) ≤
    D * a i * (k * (s * y.pg i) - q * x.pg i)
  upper : ∀ i, a i * (s * y.pg i - k * (q * x.pg i)) ≤
    D * b i * (k * (r * y.pe i) - p * x.pe i)

/-- Compare the PE lower endpoint of one gap and the PG lower endpoint
of another. If at least one is nonnegative, their product has an upper
bound free of the two unknown responses. The gaps may overlap. -/
theorem Gap.cross (h : Gap k D a b x y p q r s) (j : Gap k D a b z w u v f g)
    (i : ι) (sign : k * (p * x.pe i) ≤ r * y.pe i ∨ k * (v * z.pg i) ≤ g * w.pg i) :
    (r * y.pe i - k * (p * x.pe i)) * (g * w.pg i - k * (v * z.pg i)) ≤
    D^2 * ((k * (s * y.pg i) - q * x.pg i) * (k * (f * w.pe i) - u * z.pe i)) := by
  have pos := sub_nonneg.mpr (h.pg i)
  rcases le_total (k * (v * z.pg i)) (g * w.pg i) with up | down
  · have c := mul_le_mul_of_nonneg_right (h.lower i) (sub_nonneg.mpr up)
    have d := mul_le_mul_of_nonneg_right (j.upper i) (mul_nonneg h.nonneg pos)
    apply (mul_le_mul_iff_right₀ (h.positive i).2).mp
    linarith only [c, d]
  · have rhs := mul_nonneg (sq_nonneg D) (mul_nonneg pos (sub_nonneg.mpr (j.pe i)))
    rcases sign with left | right
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr left) (sub_nonpos.mpr down)).trans rhs
    · rw [le_antisymm down right, sub_self, mul_zero]
      exact rhs

private theorem endpoint {A B P Q R S X Y U V : ℝ}
    (hd : 0 ≤ D) (ha : 0 < A) (hb : 0 < B)
    (e₀ : P ≤ A * X ∧ A * X ≤ k * P) (e₁ : R ≤ A * Y ∧ A * Y ≤ k * R)
    (g₀ : Q ≤ B * U) (g₁ : B * V ≤ k * S)
    (inc : 0 ≤ Y - X) (bound : Y - X ≤ D * (V - U)) :
    P ≤ k * R ∧ B * (R - k * P) ≤ D * A * (k * S - Q) := by
  constructor
  · linarith only [e₀.1, e₁.2, mul_nonneg ha.le inc]
  · have lo : R - k * P ≤ A * (Y - X) := by linarith only [e₁.1, e₀.2]
    have hi : B * (V - U) ≤ k * S - Q := by linarith only [g₀, g₁]
    linarith only [mul_le_mul_of_nonneg_left lo hb.le,
      mul_le_mul_of_nonneg_left bound (mul_nonneg ha.le hb.le),
      mul_le_mul_of_nonneg_left hi (mul_nonneg hd ha.le)]

private theorem compare {X Y : Row ι} (hd : 0 ≤ D) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (first : ∀ i, (p * x.pe i ≤ a i * X.pe i ∧ a i * X.pe i ≤ k * (p * x.pe i)) ∧
                  (q * x.pg i ≤ b i * X.pg i ∧ b i * X.pg i ≤ k * (q * x.pg i)))
    (last : ∀ i, (r * y.pe i ≤ a i * Y.pe i ∧ a i * Y.pe i ≤ k * (r * y.pe i)) ∧
                 (s * y.pg i ≤ b i * Y.pg i ∧ b i * Y.pg i ≤ k * (s * y.pg i)))
    (h : Comparable D 1 X Y) : Gap k D a b x y p q r s := by
  unfold Comparable at h
  simp only [one_mul] at h
  have pe (i : ι) := endpoint hd (ha i) (hb i) (first i).1 (last i).1
    (first i).2.1 (last i).2.2 (h i).1 (h i).2.2.1
  have pg (i : ι) := endpoint hd (hb i) (ha i) (first i).2 (last i).2
    (first i).1.1 (last i).1.2 (h i).2.1 (h i).2.2.2
  exact ⟨hd, fun i => ⟨ha i, hb i⟩,
    fun i => (pe i).1, fun i => (pg i).1, fun i => (pe i).2, fun i => (pg i).2⟩

private def scale (c : ℝ) (X : Row ι) : Row ι :=
  ⟨fun i => c * X.pe i, fun i => c * X.pg i⟩

private theorem scale_seen {c : ℝ} (hc : 0 < c) (h : Seen k a b x y) :
    Seen k a b x (scale c y) := by
  obtain ⟨p, q, hp, hq, box⟩ := h
  refine ⟨c * p, c * q, mul_pos hc hp, mul_pos hc hq, fun i => ?_⟩
  obtain ⟨⟨e, f⟩, g, j⟩ := box i
  simp only [scale]
  exact ⟨⟨by linarith only [mul_le_mul_of_nonneg_left e hc.le],
    by linarith only [mul_le_mul_of_nonneg_left f hc.le]⟩,
    by linarith only [mul_le_mul_of_nonneg_left g hc.le],
    by linarith only [mul_le_mul_of_nonneg_left j hc.le]⟩

private theorem scale_step {c d : ℝ} (hd : 0 < d) (eq : d * r = c)
    (h : Comparable D r x y) : Comparable D 1 (scale c x) (scale d y) := by
  intro i
  obtain ⟨pe, pg, lo, hi⟩ := h i
  simp only [scale, one_mul, ← eq, mul_assoc, ← mul_sub]
  exact ⟨mul_nonneg hd.le pe, mul_nonneg hd.le pg,
    by linarith only [mul_le_mul_of_nonneg_left lo hd.le],
    by linarith only [mul_le_mul_of_nonneg_left hi hd.le]⟩

private theorem span {n : ℕ} {X : ℕ → Row ι}
    (steps : ∀ t < n, Comparable D 1 (X t) (X (t+1)))
    {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) : Comparable D 1 (X i) (X j) := by
  induction j, ij using Nat.le_induction with
  | base => simp [Comparable]
  | succ j _ ih =>
    intro l
    obtain ⟨p, q, e, f⟩ := ih (Nat.le_of_succ_le jn) l
    obtain ⟨r, s, g, h⟩ := steps j jn l
    exact ⟨by linarith only [p, r], by linarith only [q, s],
      by linarith only [e, g], by linarith only [f, h]⟩

/-- Joint scale inequalities implied by the observed series. -/
def Test (n : ℕ) (k D : ℝ) (m : ℕ → Row ι) : Prop :=
  ∃ (a b : ι → ℝ) (v w : ℕ → ℝ),
    (∀ t ≤ n, 0 < v t ∧ 0 < w t) ∧
    ∀ i j, i < j → j ≤ n → Gap k D a b (m i) (m j) (v i) (w i) (v j) (w j)

end Limits

/-- A single set of positive row scales works for every pair of times.
The multiplier at each step divides out the positive retention. No
lower bound on that retention or on the panel's coverage is required. -/
theorem Bounded.diagnostic [Fintype ι] {n : ℕ} {k D : ℝ} {m : ℕ → Row ι}
    (fit : Bounded n k D m) (hd : 0 ≤ D) : Limits.Test n k D m := by
  classical
  obtain ⟨a, b, X, r, ha, hb, read, steps⟩ := fit
  let c : ℕ → ℝ := Nat.rec 1 (fun t z => z / r t)
  have hc : ∀ t ≤ n, 0 < c t := by
    intro t ht
    induction t with
    | zero => exact zero_lt_one
    | succ t ih => exact div_pos (ih (Nat.le_of_succ_le ht)) (steps t ht).1
  let Y (t : ℕ) := Limits.scale (c t) (X t)
  have next : ∀ t < n, Comparable D 1 (Y t) (Y (t+1)) := by
    intro t ht
    apply Limits.scale_step (hc (t+1) ht) _ (steps t ht).2.2
    exact div_mul_cancel₀ (c t) (steps t ht).1.ne'
  choose! v w hv hw box using fun t ht => Limits.scale_seen (hc t ht) (read t ht).2
  exact ⟨a, b, v, w, fun t ht => ⟨hv t ht, hw t ht⟩,
    fun i j ij jn => Limits.compare hd ha hb (box i (ij.le.trans jn)) (box j jn)
      (Limits.span next ij.le jn)⟩

variable [Fintype ι] {n : ℕ} {k K D E : ℝ} {m : ℕ → Row ι}

private theorem observed (fit : Bounded n k D m) (hk : 0 < k) :
    ∀ t ≤ n, Positive (m t) := by
  obtain ⟨a, b, X, _, ha, hb, read, _⟩ := fit
  intro t ht i
  obtain ⟨⟨pos, _⟩, p, q, hp, hq, box⟩ := read t ht
  have pe := (mul_pos (ha i) (pos i).1).trans_le (box i).1.2
  have pg := (mul_pos (hb i) (pos i).2).trans_le (box i).2.2
  exact ⟨(mul_pos_iff_of_pos_left hp).mp ((mul_pos_iff_of_pos_left hk).mp pe),
    (mul_pos_iff_of_pos_left hq).mp ((mul_pos_iff_of_pos_left hk).mp pg)⟩

/-- Larger measurement and disparity allowances preserve any fit. -/
theorem Bounded.weaken (fit : Bounded n k D m) (hk₀ : 0 < k) (hk : k ≤ K) (hD : D ≤ E) :
    Bounded n K E m := by
  have pos := observed fit hk₀
  obtain ⟨a, b, X, r, ha, hb, read, steps⟩ := fit
  refine ⟨a, b, X, r, ha, hb, ?_, ?_⟩
  · intro t ht
    obtain ⟨comp, p, q, hp, hq, box⟩ := read t ht
    refine ⟨comp, p, q, hp, hq, fun i => ?_⟩
    obtain ⟨pe, pg⟩ := pos t ht i
    exact ⟨⟨(box i).1.1, (box i).1.2.trans (mul_le_mul_of_nonneg_right hk (mul_pos hp pe).le)⟩,
      (box i).2.1, (box i).2.2.trans (mul_le_mul_of_nonneg_right hk (mul_pos hq pg).le)⟩
  · intro t ht
    obtain ⟨p, q, h⟩ := steps t ht
    refine ⟨p, q, fun i => ?_⟩
    obtain ⟨u, v, lo, hi⟩ := h i
    exact ⟨u, v, lo.trans (mul_le_mul_of_nonneg_right hD v),
      hi.trans (mul_le_mul_of_nonneg_right hD u)⟩

private theorem larger_endpoint {P Q R S A B : ℝ}
    (hk : k ≤ K) (he : 0 ≤ E) (prod : k * D ≤ K * E)
    (ha : 0 < A) (hb : 0 < B) (hp : 0 < P) (hq : 0 < Q) (hs : 0 < S)
    (pg : Q ≤ k * S) (h : B * (R - k * P) ≤ D * A * (k * S - Q)) :
    B * (R - K * P) ≤ E * A * (K * S - Q) := by
  have lo : B * (R - K * P) ≤ B * (R - k * P) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_right hk hp.le) R) hb.le
  apply (lo.trans h).trans
  rcases le_total D E with de | ed
  · exact mul_le_mul (mul_le_mul_of_nonneg_right de ha.le)
      (sub_le_sub_right (mul_le_mul_of_nonneg_right hk hs.le) Q)
      (sub_nonneg.mpr pg) (mul_nonneg he ha.le)
  · linarith only [mul_le_mul_of_nonneg_right prod (mul_pos ha hs).le,
      mul_le_mul_of_nonneg_right ed (mul_pos ha hq).le]

/-- In the necessary test it suffices to increase k and the product k·D.
This comparison is for endpoint inequalities only. It does not construct
a new latent history when the disparity bound is reduced. -/
theorem Bounded.relaxed (fit : Bounded n k D m) (hk₀ : 0 < k) (hd : 0 ≤ D)
    (hk : k ≤ K) (he : 0 ≤ E) (prod : k * D ≤ K * E) : Limits.Test n K E m := by
  have obs := observed fit hk₀
  obtain ⟨a, b, v, w, pos, gap⟩ := fit.diagnostic hd
  refine ⟨a, b, v, w, pos, ?_⟩
  intro i j ij jn
  have g := gap i j ij jn
  have pe (t : ℕ) (ht : t ≤ n) (l : ι) := mul_pos (pos t ht).1 (obs t ht l).1
  have pg (t : ℕ) (ht : t ≤ n) (l : ι) := mul_pos (pos t ht).2 (obs t ht l).2
  have hi := ij.le.trans jn
  exact ⟨he, g.positive,
    fun l => (g.pe l).trans (mul_le_mul_of_nonneg_right hk (pe j jn l).le),
    fun l => (g.pg l).trans (mul_le_mul_of_nonneg_right hk (pg j jn l).le),
    fun l => larger_endpoint hk he prod (g.positive l).1 (g.positive l).2
      (pe i hi l) (pg i hi l) (pg j jn l) (g.pg l) (g.lower l),
    fun l => larger_endpoint hk he prod (g.positive l).2 (g.positive l).1
      (pg i hi l) (pe i hi l) (pe j jn l) (g.pe l) (g.upper l)⟩

end LipidTiming
