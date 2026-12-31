import Population.Family

/-! # Equal-weight populations with two distinct switch groups -/

namespace Population
open Set
noncomputable section

def Empirical (n : ℕ) (p : Mix) : Prop :=
  p.size = n ∧ ∀ i, p.weight i = 1/(n:ℝ)

def grouped (a b : ℝ) (k j : ℕ) (positive : 0 < k+j) : Mix where
  size := k+j
  time := Fin.addCases (fun _ => a) (fun _ => b)
  weight := fun _ => 1/((k+j:ℕ):ℝ)
  positive := fun _ => by positivity
  mass := by
    have nonzero : ((k+j:ℕ):ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div, div_self nonzero]

theorem grouped_equal (a b : ℝ) (k j : ℕ) (positive : 0 < k+j) :
    Empirical (k+j) (grouped a b k j positive) :=
  ⟨rfl, fun _ => rfl⟩

theorem grouped_times (a b : ℝ) (k j : ℕ) (positive : 0 < k+j) :
    ∀ i, (grouped a b k j positive).time i = a ∨ (grouped a b k j positive).time i = b := by
  intro i
  refine Fin.addCases (m := k) (n := j) (fun x => ?_) (fun x => ?_) i
  · left
    change @Fin.addCases k j (fun _ => ℝ) (fun _ => a) (fun _ => b) (Fin.castAdd j x) = a
    rw [Fin.addCases_left]
  · right
    change @Fin.addCases k j (fun _ => ℝ) (fun _ => a) (fun _ => b) (Fin.natAdd k x) = b
    rw [Fin.addCases_right]

theorem grouped_mean (a b : ℝ) (k j : ℕ) (positive : 0 < k+j) (f : Probe) :
    (grouped a b k j positive).mean f = (k*f a + j*f b)/((k+j:ℕ):ℝ) := by
  change (∑ i : Fin (k+j), 1 / ((k+j:ℕ):ℝ) *
    f (@Fin.addCases k j (fun _ => ℝ) (fun _ => a) (fun _ => b) i)) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem moment_shift (p : Mix) (f : Probe) (x : ℝ) :
    p.mean (fun t => (f t-x)^2) = p.variance f + (p.mean f-x)^2 := by
  calc
    _ = p.mean (fun t => (f t)^2 + (-2*x*f t+x^2)) := p.congr fun i => by ring
    _ = _ := by
      rw [p.add (fun t => (f t)^2) (fun t => -2*x*f t+x^2), p.affine, p.variance_eq]
      ring

end
end Population
