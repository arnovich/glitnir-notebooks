import Mathlib.Tactic.NormNum
import LipidTiming.Boxes

/-! # Exact fits for two selections of palmitate A

Use the six samples at minutes 1, 2, 5, 10, 15 and 20. The two
selections have independent calibrations. In each, L = U = 1, so the
readings are exact. Only the selected columns enter the comparisons.
-/

namespace LipidTiming.Selected

private def entry (v : List ℕ) (t : ℕ) : ℕ := v[t]?.getD 0

/-- At zero measurement error the two scale lists and the fixed gains
determine both amount tables. The response in PG is the reciprocal gain. -/
private def amounts (v w : List ℕ) (g : Fin 10 → ℕ) : Boxes where
  P t i := entry v t * (palmAInts t).pe i
  Q t i := entry w t * g i * (palmAInts t).pg i
  v := entry v
  w := entry w
  gain := g

/-- Omit 14:0/17:1. The entry at its unused index is one. -/
def nineData : Boxes := amounts
  [94888, 80963554, 422380953, 917328462344, 99622876939491, 16951374166704360]
  [1000, 24045, 29008, 68974929, 17261053079, 3010200280847]
  ![15468, 1, 8144, 1813, 3431, 7652, 1933, 2778, 7345, 2719]

/-- Retain only labels built from 16:0, 16:1 and 18:1. -/
def fiveData : Boxes := amounts
  [122681, 104677504, 1224963865, 95478775937, 16752315452503, 2847888388813270]
  [1000, 15890, 30254, 2086053, 981707232, 171175219820]
  ![1, 1, 1, 5107, 9953, 1, 5851, 8823, 1, 8427]

theorem nine_test : nineData.test palmAInts dropOne 5 1 1 1000 1153 = true := by
  decide +kernel

theorem five_test : fiveData.test palmAInts LipidTiming.five 5 1 1 1000 1099 = true := by
  decide +kernel

/-- Strict increment factor 1.153 for the nine-feature panel. -/
theorem nine :
    ∃ (a b : Fin 9 → ℝ) (X : ℕ → Row (Fin 9)), (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      (∀ t ≤ 5, Positive (X t) ∧ Seen 1 a b (pullback dropOne palmA t) (X t)) ∧
      ∀ t < 5, Increases 1.153 (X t) (X (t+1)) :=
  nineData.valid palmAInts dropOne (by decide) (by decide) (by norm_num) (by norm_num) nine_test

/-- Strict increment factor 1.099 for the five-feature panel. -/
theorem five :
    ∃ (a b : Fin 5 → ℝ) (X : ℕ → Row (Fin 5)), (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      (∀ t ≤ 5, Positive (X t) ∧ Seen 1 a b (pullback LipidTiming.five palmA t) (X t)) ∧
      ∀ t < 5, Increases 1.099 (X t) (X (t+1)) :=
  fiveData.valid palmAInts LipidTiming.five (by decide) (by decide) (by norm_num)
    (by norm_num) five_test

end LipidTiming.Selected
