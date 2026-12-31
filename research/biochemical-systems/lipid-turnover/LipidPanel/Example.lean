import Mathlib.Tactic.NormNum
import LipidPanel.Contrast
import LipidPanel.Screen

/-! # A two-edge contradiction at 5 percent

Work with the nine-feature panel. Indices 0, 1 and 4 are the
labels 14:0/16:1, 14:0/18:1 and 16:0/17:1 respectively. The two
inequalities concern the same response ratio in opposite directions.
The other six coordinates play no part in this contradiction.
-/

namespace LipidPanel.Screen
noncomputable section

private abbrev cis := Contrast.pullback Contrast.omit cisB
private abbrev ole := Contrast.pullback Contrast.omit oleB
private abbrev k := factor 0.05

variable {α : Fin 9 → ℝ} {n : ℕ} {m : ℕ → Row (Fin 9)}

private theorem positive (fit : Reduced n k α m) : ∀ t ≤ n, Positive (m t) := by
  obtain ⟨hk, ha, _, obs, _⟩ := fit
  intro t ht i
  obtain ⟨pos, _, _, hv, hw, h⟩ := obs t ht
  have hp := zero_lt_one.trans_le hk
  exact ⟨pos_of_mul_pos_right (pos_of_mul_pos_right
    ((pos i).1.trans_le (h i).1.2) hp.le) hv.le,
    pos_of_mul_pos_right (pos_of_mul_pos_right (pos_of_mul_pos_right
      ((pos i).2.trans_le (h i).2.2) hp.le) (ha i).le) hw.le⟩

private abbrev pe (m : ℕ → Row (Fin 9)) (r : ℕ) := (m r).pe
private abbrev pg (m : ℕ → Row (Fin 9)) (r : ℕ) := (m r).pg

private theorem cis_bound (fit : Reduced 6 k α cis) : 0.517 * α 4 ≤ α 1 := by
  have a := Growth.jump (x := pe cis) (k := k) (s := 0) (t := 6) (by decide) 0
  have b := Growth.join
    (Growth.jump (x := pg cis) (k := k) (s := 0) (t := 1) (by decide) 1)
    (Growth.jump (t := 6) (by decide) 0)
  have f := edge fit (positive fit) le_rfl a b 1 4
  apply le_trans _ f.2
  apply mul_le_mul_of_nonneg_right _ (fit.2.1 4).le
  norm_num [ratio, min_def, k, factor, pe, pg, cis, Contrast.pullback,
    Contrast.omit, Fin.succAbove, cisB, cisBInts, Integers.read]

private theorem ole_bound (fit : Reduced 4 k α ole) : 2.099 * α 1 ≤ α 4 := by
  have a := Growth.jump (x := pe ole) (k := k) (s := 1) (t := 4) (by decide) 1
  have b := Growth.join
    (Growth.jump (x := pg ole) (k := k) (s := 1) (t := 2) (by decide) 4)
    (Growth.join (Growth.jump (t := 3) (by decide) 1)
      (Growth.jump (t := 4) (by decide) 0))
  have f := edge fit (positive fit) le_rfl a b 4 1
  apply le_trans _ f.2
  apply mul_le_mul_of_nonneg_right _ (fit.2.1 1).le
  norm_num [ratio, min_def, k, factor, pe, pg, ole, Contrast.pullback,
    Contrast.omit, Fin.succAbove, oleB, oleBInts, Integers.read]

/-- From minute 3 to 41, the B series of cis-vaccenate and
palmitoylate PL demand incompatible relative responses. -/
theorem incompatible
    (x : Reduced 6 (factor 0.05) α (Contrast.pullback Contrast.omit cisB))
    (y : Reduced 4 (factor 0.05) α (Contrast.pullback Contrast.omit oleB)) : False := by
  have a : Edge α 4 1 0.517 := ⟨by norm_num, cis_bound x⟩
  have b : Edge α 1 4 2.099 := ⟨by norm_num, ole_bound y⟩
  have h := (a.join b).cycle (x.2.1 4)
  norm_num at h

end
end LipidPanel.Screen
