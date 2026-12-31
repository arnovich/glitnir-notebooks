import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import LipidPanel.Model

/-! # Different retention fractions, one incoming composition

Proportional nonnegative additions give a sufficient test for this model.
With no lower bound on measured shares, the same corrected trace permits
fits with both retention fractions arbitrarily close to one. The model
also permits complete replacement, so we claim only sufficiency.
-/

namespace LipidPanel
noncomputable section

variable {ι : Type*}

/-- A corrected trace with proportional additions. The positive factor
may differ from one interval to the next. -/
def FlexReduced (n : ℕ) (k : ℝ) (α : ι → ℝ) (m : ℕ → Row ι) : Prop :=
  1 ≤ k ∧ (∀ i, 0 < α i) ∧ ∃ x : ℕ → Row ι,
    (∀ t, t ≤ n → Positive (x t) ∧
      ∃ v w : ℝ, 0 < v ∧ 0 < w ∧ ∀ i,
        (v * (m t).pe i ≤ (x t).pe i ∧ (x t).pe i ≤ k * (v * (m t).pe i)) ∧
        (α i * (w * (m t).pg i) ≤ (x t).pg i ∧
          (x t).pg i ≤ k * (α i * (w * (m t).pg i)))) ∧
    ∀ t, t < n → ∃ β : ℝ, 0 < β ∧ ∀ i, (x t).pe i ≤ (x (t+1)).pe i ∧
      (x (t+1)).pe i - (x t).pe i = β * ((x (t+1)).pg i - (x t).pg i)

/-- Recover the bounds for a single signal after removing the fixed gain
and normalizing by the total for its class. -/
private theorem restore {a b k v m u T : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < T)
    (bounds : a / b * (v * m) ≤ u ∧ u ≤ k * (a / b * (v * m))) :
    v / T * m ≤ b * (u / a / T) ∧ b * (u / a / T) ≤ k * (v / T * m) := by
  have pos := div_pos ha hb
  have eq : b * (u / a / T) = u / (a / b) / T := by field_simp
  rw [eq, div_mul_eq_mul_div, ← mul_div_assoc k, div_le_div_iff_of_pos_right ht,
    div_le_div_iff_of_pos_right ht, le_div_iff₀' pos, div_le_iff₀' pos, mul_left_comm (a / b) k]
  exact bounds

variable [Fintype ι]

/-- Each class keeps its own fraction of the old composition. The incoming
shares agree, including the unobserved remainder. -/
def FlexStep (x y x' y' : ι → ℝ) : Prop :=
  ∃ (s r : ℝ) (z : ι → ℝ), 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧
    (∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ 1 ∧ ∀ i,
      x' i = s * x i + (1 - s) * z i ∧ y' i = r * y i + (1 - r) * z i

/-- Fit the observed rows with fixed gains and separate retention fractions. -/
def FlexFits (n : ℕ) (k : ℝ) (a b : ι → ℝ) (m : ℕ → Row ι) : Prop :=
  1 ≤ k ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ ∃ x : ℕ → Row ι,
    (∀ t, t ≤ n → Composition (x t) ∧ Seen k a b (m t) (x t)) ∧
    ∀ t, t < n → FlexStep (x t).pe (x t).pg (x (t+1)).pe (x (t+1)).pg

/-- Both classes retain more than 1 − η of their old composition.
Their retention fractions therefore differ by less than η. -/
def NearStep (η : ℝ) (x y x' y' : ι → ℝ) : Prop :=
  ∃ (s r : ℝ) (z : ι → ℝ), 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧
    1 - η < s ∧ 1 - η < r ∧ (∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ 1 ∧ ∀ i,
      x' i = s * x i + (1 - s) * z i ∧ y' i = r * y i + (1 - r) * z i

/-- In every row the measured features together occupy less than η of
each class. In every gap the fraction replaced is also less than η. -/
def NearFits (n : ℕ) (k : ℝ) (a b : ι → ℝ) (m : ℕ → Row ι) (η : ℝ) : Prop :=
  1 ≤ k ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ ∃ x : ℕ → Row ι,
    (∀ t, t ≤ n → Composition (x t) ∧ Seen k a b (m t) (x t) ∧
      (∑ i, (x t).pe i) < η ∧ (∑ i, (x t).pg i) < η) ∧
    ∀ t, t < n → NearStep η (x t).pe (x t).pg (x (t+1)).pe (x (t+1)).pg

variable {x y x' y' : ι → ℝ} {B η : ℝ}

/-- Forget the two smallness conditions. -/
theorem NearFits.flex {n : ℕ} {k : ℝ} {a b : ι → ℝ} {m : ℕ → Row ι}
    (h : NearFits n k a b m η) : FlexFits n k a b m := by
  obtain ⟨hk, ha, hb, X, row, move⟩ := h
  refine ⟨hk, ha, hb, X, fun t ht => ⟨(row t ht).1, (row t ht).2.1⟩, ?_⟩
  intro t ht
  obtain ⟨s, r, z, hs, hs', hr, hr', _, _, rest⟩ := move t ht
  exact ⟨s, r, z, hs, hs', hr, hr', rest⟩

/-- One background amount works throughout both histories. Choosing B
is equivalent to scaling the measured amounts by 1/B and adding one. -/
private theorem background {n : ℕ} {p q : ℕ → ι → ℝ}
    (hp : ∀ t ≤ n, ∀ i, 0 < p t i) (hq : ∀ t ≤ n, ∀ i, 0 < q t i) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ≤ n, (∑ i, p t i) < η * B ∧ (∑ i, q t i) < η * B := by
  let f (t : ℕ) := (∑ i, p t i) + ∑ i, q t i
  have pe (t : ℕ) (ht : t ≤ n) : 0 ≤ ∑ i, p t i :=
    Finset.sum_nonneg fun i _ => (hp t ht i).le
  have pg (t : ℕ) (ht : t ≤ n) : 0 ≤ ∑ i, q t i :=
    Finset.sum_nonneg fun i _ => (hq t ht i).le
  have pos (t : ℕ) (ht : t ∈ Finset.range (n+1)) : 0 ≤ f t := by
    have le := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    exact add_nonneg (pe t le) (pg t le)
  let bound := 1 + ∑ t ∈ Finset.range (n+1), f t
  refine ⟨bound / η, div_pos (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg pos)) hη, ?_⟩
  intro t ht
  rw [mul_div_cancel₀ _ hη.ne']
  have lt : f t < bound :=
    (Finset.single_le_sum pos (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))).trans_lt
      (lt_add_of_pos_left _ one_pos)
  exact ⟨(le_add_of_nonneg_right (pg t ht)).trans_lt lt,
    (le_add_of_nonneg_left (pe t ht)).trans_lt lt⟩

private def mass (B : ℝ) (x : ι → ℝ) : ℝ := B + ∑ i, x i

private def share (B : ℝ) (x : ι → ℝ) : ι → ℝ := fun i => x i / mass B x

private theorem mass_pos (hB : 0 < B) (hx : ∀ i, 0 < x i) : 0 < mass B x :=
  add_pos_of_pos_of_nonneg hB (Finset.sum_nonneg fun i _ => (hx i).le)

private theorem share_sum (hB : 0 < B) (hη : 0 < η) (hx : ∀ i, 0 < x i)
    (small : (∑ i, x i) < η * B) :
    (∑ i, share B x i) ≤ 1 ∧ (∑ i, share B x i) < η := by
  have pos := mass_pos hB hx
  simp only [share, ← Finset.sum_div, div_le_one pos, div_lt_iff₀ pos]
  unfold mass
  exact ⟨le_add_of_nonneg_left hB.le, small.trans_le (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hx i).le)) hη.le)⟩

/-- The measured increase determines the incoming composition unless it
vanishes, in which case every measured coordinate is unchanged. -/
private theorem arrival {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ∃ z : ι → ℝ, (∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ 1 ∧
      ∀ i, d i = (∑ j, d j) * z i := by
  have nonneg : 0 ≤ ∑ j, d j := Finset.sum_nonneg fun i _ => hd i
  rcases nonneg.eq_or_lt with e | pos
  · have zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hd i).mp e.symm
    exact ⟨fun _ => 0, fun _ => le_rfl, by simp,
      fun i => by rw [mul_zero]; exact zero i (Finset.mem_univ i)⟩
  · exact ⟨fun i => d i / (∑ j, d j), fun i => div_nonneg (hd i) pos.le,
      by rw [← Finset.sum_div, div_self pos.ne'], fun i => (mul_div_cancel₀ _ pos.ne').symm⟩

/-- The retained fraction is the ratio of old to new totals. What arrives
cannot exceed the measured share in the new row. -/
private theorem retained {z : ι → ℝ} (hB : 0 < B) (hx : ∀ i, 0 < x i)
    (hx' : ∀ i, 0 < x' i) (small : (∑ i, share B x' i) < η)
    (le : ∀ i, x i ≤ x' i)
    (add : ∀ i, x' i - x i = (mass B x' - mass B x) * z i) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 1 - η < s ∧
      ∀ i, share B x' i = s * share B x i + (1 - s) * z i := by
  have old := mass_pos hB hx
  have new := mass_pos hB hx'
  refine ⟨mass B x / mass B x', (div_pos old new).le, (div_le_one new).mpr ?_,
    (lt_div_iff₀ new).mpr ?_, fun i => ?_⟩
  · exact add_le_add_right (Finset.sum_le_sum fun i _ => le i) _
  · simp only [share, ← Finset.sum_div, div_lt_iff₀ new] at small
    have nonneg : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => (hx i).le
    unfold mass at small ⊢
    linarith only [small, nonneg]
  · unfold share
    field_simp
    linarith only [add i]

private theorem proportional {β : ℝ} (hb : 0 < β) (hB : 0 < B)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hx' : ∀ i, 0 < x' i) (hy' : ∀ i, 0 < y' i)
    (sx : (∑ i, share B x' i) < η) (sy : (∑ i, share B y' i) < η)
    (le : ∀ i, x i ≤ x' i) (delta : ∀ i, x' i - x i = β * (y' i - y i)) :
    NearStep η (share B x) (share B y) (share B x') (share B y') := by
  have dy (i : ι) : 0 ≤ y' i - y i :=
    nonneg_of_mul_nonneg_right ((delta i) ▸ sub_nonneg.mpr (le i)) hb
  obtain ⟨z, hz, hz', eq⟩ := arrival dy
  have pg (i : ι) : y' i - y i = (mass B y' - mass B y) * z i := by
    rw [mass, mass, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact eq i
  have growth : mass B x' - mass B x = β * (mass B y' - mass B y) := by
    simp only [mass, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, delta]
  have pe (i : ι) : x' i - x i = (mass B x' - mass B x) * z i := by
    rw [delta, growth, mul_assoc, ← pg]
  obtain ⟨s, hs, hs', ns, ex⟩ := retained hB hx hx' sx le pe
  obtain ⟨r, hr, hr', nr, ey⟩ := retained hB hy hy' sy (fun i => sub_nonneg.mp (dy i)) pg
  exact ⟨s, r, z, hs, hs', hr, hr', ns, nr, hz, hz', fun i => ⟨ex i, ey i⟩⟩

/-- Fixed gains and proportional additions permit arbitrarily small
replacement in both classes when the measured shares can also be small.
The same background amount works at every time. -/
theorem near_fits_of_reduced {n : ℕ} {k : ℝ} {a b : ι → ℝ} {m : ℕ → Row ι}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (h : FlexReduced n k (fun i => a i / b i) m) (hη : 0 < η) : NearFits n k a b m η := by
  obtain ⟨hk, _, X, read, step⟩ := h
  let p (t : ℕ) (i : ι) := (X t).pe i / a i
  let q (t : ℕ) (i : ι) := (X t).pg i / a i
  have hp (t : ℕ) (ht : t ≤ n) (i : ι) : 0 < p t i := div_pos ((read t ht).1 i).1 (ha i)
  have hq (t : ℕ) (ht : t ≤ n) (i : ι) : 0 < q t i := div_pos ((read t ht).1 i).2 (ha i)
  obtain ⟨B, hB, small⟩ := background hp hq hη
  have peSum (t : ℕ) (ht : t ≤ n) := share_sum hB hη (hp t ht) (small t ht).1
  have pgSum (t : ℕ) (ht : t ≤ n) := share_sum hB hη (hq t ht) (small t ht).2
  refine ⟨hk, ha, hb, fun t => ⟨share B (p t), share B (q t)⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨_, v, w, hv, hw, seen⟩ := read t ht
    have pe := mass_pos hB (hp t ht)
    have pg := mass_pos hB (hq t ht)
    refine ⟨⟨fun i => ⟨div_pos (hp t ht i) pe, div_pos (hq t ht i) pg⟩,
      (peSum t ht).1, (pgSum t ht).1⟩, ?_, (peSum t ht).2, (pgSum t ht).2⟩
    refine ⟨v / mass B (p t), w / mass B (q t), div_pos hv pe, div_pos hw pg, fun i => ⟨?_, ?_⟩⟩
    · exact restore (ha i) (ha i) pe (by simpa only [div_self (ha i).ne', one_mul] using (seen i).1)
    · exact restore (ha i) (hb i) pg (seen i).2
  · intro t ht
    obtain ⟨β, hβ, add⟩ := step t ht
    refine proportional hβ hB (hp t ht.le) (hq t ht.le) (hp _ ht) (hq _ ht)
      (peSum _ ht).2 (pgSum _ ht).2
      (fun i => div_le_div_of_nonneg_right (add i).1 (ha i).le) ?_
    intro i
    simp only [p, q, ← sub_div, (add i).2, mul_div_assoc]

/-- A trace with proportional nonnegative additions gives a physical fit
with a shared incoming composition and separate retention fractions. -/
theorem flex_fits_of_reduced {n : ℕ} {k : ℝ} {a b : ι → ℝ} {m : ℕ → Row ι}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (h : FlexReduced n k (fun i => a i / b i) m) : FlexFits n k a b m :=
  (near_fits_of_reduced ha hb h one_pos).flex

end
end LipidPanel
