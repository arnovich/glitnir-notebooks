import PeriodicFlow.CrowdBest

namespace PeriodicFlow
open Set
open scoped InnerProductSpace

example (N : ℝ) {B : ℝ} (hb : 0 ≤ B) (V : Spectrum) :
    ∃ A : Fan, CrowdSparse N B A ∧ fanAbs N A V = crowdBest N B V :=
  crowd_best_exists N hb V

example {N B : ℝ} {A : Fan} (V : Spectrum) (h : CrowdSparse N B A) :
    fanAbs N A V ≤ crowdBest N B V :=
  crowd_best_le V h

-- A winner dominates every admissible selection at the same state.
example (N : ℝ) {B : ℝ} (hb : 0 ≤ B) (V : Spectrum) :
    ∃ A : Fan, CrowdSparse N B A ∧ ∀ C : Fan, CrowdSparse N B C → fanAbs N C V ≤ fanAbs N A V := by
  obtain ⟨A,allowed,eq⟩ := crowd_best_exists N hb V
  exact ⟨A,allowed,fun _ h => (crowd_best_le V h).trans_eq eq.symm⟩

-- The zero field has zero optimal work even with a large allowance.
example (N : ℝ) {B : ℝ} (hb : 0 ≤ B) : crowdBest N B 0 = 0 := by
  obtain ⟨A,_,eq⟩ := crowd_best_exists N hb 0
  rw [← eq]
  have off (k q : RefGrid) : triExchange 0 k q = 0 := by
    change -(Complex.I * ⟪refVector k, (0 : RefSpace)⟫_ℂ * ⟪(0 : RefSpace), (0 : RefSpace)⟫_ℂ).re = 0
    simp
  simp [fanAbs,fanWork,off]

example {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T B : ℝ}
    (cut : LogCut (2^n) T Z u f) (hb : 0 ≤ B) :
    ContinuousOn (fun t => crowdBest (2^n) B (velocity frequency (u t))) (Icc 0 T) :=
  crowd_best_cont cut hb

#print axioms crowd_best_le
#print axioms crowd_best_exists
#print axioms crowd_best_cont

end PeriodicFlow
