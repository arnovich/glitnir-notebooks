import LipidTiming.Align
import LipidTiming.Exact
import LipidTiming.Necessary
import LipidTiming.Scaling
import LipidTiming.Trajectory

/-! # Constructing continuous histories

We can prescribe the retention sequence before choosing the scales.
For unrestricted timing and input variation we can even prescribe
all the fixed channel responses. The constructive proofs give
positive rates and a common input with strictly positive coordinates.
-/

namespace LipidTiming
noncomputable section

open Filter

variable {ι : Type*} [Fintype ι] {n : ℕ} {a b : ι → ℝ}
  {m : ℕ → Row ι} {r : ℕ → ℝ} {D H k : ℝ}

def Prescribed (n : ℕ) (r : ℕ → ℝ) : Prop := ∀ t < n, 0 < r t ∧ r t < 1

def History (n : ℕ) (k D H : ℝ) (a b : ι → ℝ) (m : ℕ → Row ι) (r : ℕ → ℝ) : Prop :=
  (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
  ∃ X : ℕ → Row ι,
    (∀ t ≤ n, Interior (X t) ∧ Seen k a b (m t) (X t)) ∧
    ∀ t < n, ∃ g : Gap (r t) (X t) (X (t+1)), g.Active ∧ g.Skew D ∧ g.Range H

theorem History.fits (h : History n k D H a b m r) : Fits n k D H m r := by
  obtain ⟨ha, hb, X, hx, G⟩ := h
  refine ⟨a, b, X, ha, hb, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨⟨p,q⟩, seen⟩ := hx t ht
    exact ⟨⟨fun i => ⟨p.1 i,q.1 i⟩, p.2.le, q.2.le⟩, seen⟩
  · obtain ⟨g, _, h'⟩ := G t ht
    exact ⟨g, h'⟩

/-- For any finite positive table and any fixed gains, every prescribed
sequence is possible with finite limits on timing and source variation.
The limits can depend on the table, gains and prescribed sequence. -/
theorem exact_history (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hm : ∀ t ≤ n, Positive (m t)) (hr : Prescribed n r) :
    ∀ᶠ D : ℝ in atTop, History n 1 D D a b m r := by
  obtain ⟨X,z,hx,hz⟩ := exact_rows ha hb hm hr
  have E : ∀ᶠ D : ℝ in atTop, ∀ j : Fin n, Matched (trade D D) (z j.val) :=
    eventually_all.mpr fun j => eventually_matched (hz j.val j.isLt).1
  filter_upwards [eventually_gt_atTop (1 : ℝ), E] with D hd match'
  exact ⟨ha, hb, X, hx, fun t ht =>
    realize (hr t ht) (hx t ht.le).1 hd hd (match' ⟨t, ht⟩) (hz t ht).2⟩

theorem trade_gt (hd : 1 < D) (hh : 1 < H) : 1 < trade D H := by
  rw [trade, lt_div_iff₀ (by linarith : 0 < D+H)]
  linarith only [mul_pos (sub_pos.mpr hd) (sub_pos.mpr hh)]

theorem of_increments (hd : 1 < D) (hh : 1 < H) (hr : Prescribed n r)
    (inc : ∃ (a b : ι → ℝ) (X : ℕ → Row ι),
      (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      (∀ t ≤ n, Positive (X t) ∧ Seen k a b (m t) (X t)) ∧
      ∀ t < n, Increases (trade D H) (X t) (X (t+1))) :
    ∃ a b, History n k D H a b m r := by
  obtain ⟨a,b,X,ha,hb,hx,steps⟩ := inc
  obtain ⟨Y,z,hy,hz⟩ := scale_rows (trade_gt hd hh) hx steps hr
  exact ⟨a,b,ha,hb,Y,hy, fun t ht =>
    realize (hr t ht) (hy t ht.le).1 hd hh (hz t ht).1 (hz t ht).2⟩

theorem Aligned.history (h : Aligned n (k * trade D H) m)
    (hk : 1 ≤ k) (hd : 1 < D) (hh : 1 < H)
    (hm : ∀ t ≤ n, Positive (m t)) (hr : Prescribed n r) :
    ∃ a b, History n k D H a b m r :=
  of_increments hd hh hr (h.design hk (trade_gt hd hh) hm)

end
end LipidTiming
