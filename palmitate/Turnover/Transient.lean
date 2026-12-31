module

public import Turnover.Rates

/-! Four expressions share the same cumulative output, but count different
remaining pools. Each expression only needs to rise when it is below the
bound and at most its predecessor. -/

@[expose] public section
noncomputable section
namespace Turnover
open Set

/-- Four initial inequalities, without a choice of active branch. -/
def Start (x : State) (X d : ℝ) : Prop :=
  d ≤ X - x.W ∧ d ≤ x.first ∧ d ≤ x.second ∧ d ≤ 27

theorem Start.of_pools {x : State} {X d : ℝ} (hx : x.Physical)
    (hw : x.W ≤ X - d) (hp : d ≤ x.P) (hd : d ≤ 27) : Start x X d :=
  ⟨by linarith only [hw], hp.trans (State.first_ge hx),
    hp.trans (State.second_ge hx), hd⟩

theorem enough_L {x : State} (hx : x.Physical) (hle : x.second ≤ x.first) :
    0.2 ≤ x.L := by
  have hb := hx.b_le
  unfold eB at hb
  unfold State.first State.second u v at hle
  linarith only [hb, hx.c, hle]

variable {a b X r : ℝ} {z : ℝ → State}

/-- Apply the four comparisons to gross production or to retained stock
by subtracting a constant rate or actual removal respectively. -/
theorem stages (hz : Balance z (Icc a b)) (hd : Clamped z (Icc a b))
    (h : Target X r) {A q : ℝ → ℝ} {k : ℝ}
    (dA : ∀ t ∈ Icc a b, HasDerivWithinAt A ((z t).J - q t) (Icc a b) t)
    (initial : Start (z a) X (k - A a))
    (low : ∀ t ∈ Icc a b, A t < k → q t ≤ r)
    (high : ∀ t ∈ Icc a b, A t + X - (z t).W < k →
      X - (z t).W ≤ 27 → q t < (z t).removal) :
    ∀ t ∈ Icc a b, k ≤ A t + X - (z t).W ∧ k ≤ A t + (z t).first ∧
      k ≤ A t + (z t).second ∧ k ≤ A t + 27 := by
  have df (t) (ht : t ∈ Icc a b) :=
    ((dA t ht).add_const X).sub (hz.dW t ht)
  have dg (t) (ht : t ∈ Icc a b) :=
    (dA t ht).add (((hz.dP t ht).add (hz.dL t ht)).add ((hz.db t ht).const_mul u))
  have dh (t) (ht : t ∈ Icc a b) :=
    (dA t ht).add (((hz.dP t ht).add_const 0.21).add ((hz.dc t ht).const_mul v))
  have dj (t) (ht : t ∈ Icc a b) := (dA t ht).add_const 27
  refine four_bounds (fun t ht => (df t ht).continuousWithinAt)
    (fun t ht => (dg t ht).continuousWithinAt)
    (fun t ht => (dh t ht).continuousWithinAt)
    (fun t ht => (dj t ht).continuousWithinAt) ?_ ?_
  · obtain ⟨i, j, l, m⟩ := initial
    exact ⟨by linarith only [i], by linarith only [j],
      by linarith only [l], by linarith only [m]⟩
  intro t ht
  have hx := hz.physical t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hk hle
    exact ⟨_, df t ht, by linarith only [high t ht hk (by linarith only [hle])]⟩
  · intro hk hle
    have hf := (State.P_nonneg _ hx).trans (State.first_ge hx)
    have hw : (z t).W ≤ X := by linarith only [hle, hf]
    have hb := State.first_rate h hx (hd t ht) hw
    have hq := low t ht (by linarith only [hk, hf])
    exact ⟨_, dg t ht, by linarith only [hb, hq]⟩
  · intro hk hle
    have hs := (State.P_nonneg _ hx).trans (State.second_ge hx)
    have hl := enough_L hx (by linarith only [hle])
    have hc := State.second_rate hx (hd t ht) hl
    have hq := low t ht (by linarith only [hk, hs])
    exact ⟨_, dh t ht, by linarith only [hc, hq, h.rate]⟩
  · intro hk hle
    have hj := State.final_rate hx (by linarith only [hle])
    have hq := low t ht (by linarith only [hk])
    exact ⟨_, dj t ht, by linarith only [hj, hq, h.rate]⟩

/-- The terminal PA term makes the bound stronger when very little
precursor remains. -/
theorem gross_bounds (hz : Balance z (Icc a b)) (hd : Clamped z (Icc a b))
    (h : Target X r) {d : ℝ} (hi : Start (z a) X d)
    (t : ℝ) (ht : t ∈ Icc a b) :
    r * (t-a) + d - (z t).second ≤ (z t).G - (z a).G ∧
    r * (t-a) + d - 27 ≤ (z t).G - (z a).G := by
  let A := fun s => (z s).G - r * s
  have dA (s) (hs : s ∈ Icc a b) :
      HasDerivWithinAt A ((z s).J - r) (Icc a b) s := by
    exact ((hz.dG s hs).sub ((hasDerivWithinAt_id s (Icc a b)).const_mul r)).congr_deriv
      (by simp)
  have hh := stages hz hd h (A := A) (q := fun _ => r) (k := d + A a) dA
    (by simpa only [add_sub_cancel_right] using hi) (fun _ _ _ => le_rfl)
    (fun s _ _ hw => h.loss.trans_le (mul_le_mul_of_nonneg_left
      (by linarith only [hw] : X - 27 ≤ (z s).W) (by norm_num [growth]))) t ht
  obtain ⟨_, _, hp, hg⟩ := hh
  unfold A at hp hg
  constructor <;> linarith only [hp, hg]

/-- Cumulative gross synthesis. The lower bound keeps a credit d from the
actual initial pools and makes no demand on any future concentration. -/
theorem production (hz : Balance z (Icc a b)) (hd : Clamped z (Icc a b))
    (h : Target X r) {d : ℝ} (hi : Start (z a) X d)
    (t : ℝ) (ht : t ∈ Icc a b) :
    r * (t - a) + d - 27 ≤ (z t).G - (z a).G :=
  (gross_bounds hz hd h hi t ht).2

/-- Retained stock stays at or above k minus 27 µM under the
initial-pool inequalities. -/
theorem stock_floor (hz : Balance z (Icc a b)) (hd : Clamped z (Icc a b))
    (h : Target X r) {k : ℝ} (hi : Start (z a) X (k - (z a).W))
    (hX : k ≤ X) (hk : growth * k ≤ r)
    (t : ℝ) (ht : t ∈ Icc a b) : k - 27 ≤ (z t).W := by
  have hh := stages hz hd h (A := fun s => (z s).W) (q := fun s => (z s).removal)
    (k := k) hz.dW hi (fun _ _ hl =>
      (mul_le_mul_of_nonneg_left hl.le (by norm_num [growth])).trans hk)
    (fun _ _ hlow _ => False.elim (by linarith only [hX, hlow])) t ht
  linarith only [hh.2.2.2]

end Turnover
