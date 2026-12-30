import PeriodicFlow.TriadCrossing
import PeriodicFlow.TriadStair

/-! The sum of the efficiency losses can have order 1/L over an octave.
The lower bound applies even to different fields at each step. -/
namespace PeriodicFlow
open Finset Set

theorem triad_stair_range (rule : TriadComparableRule) {n : ℕ} (hn : 0 < n) {V : Spectrum} (data : PhysicalData V)
    {c : ℝ} (edges : ∀ j < 2*n, 1-c/(2*(n:ℝ))^2 ≤
      triadEfficiency (frequency (triadStairMode n (2*n))) V (triadStairMode n (j+1)) (triadStairMode n j)) :
    let q := triadStairMode n
    let K := frequency (q (2*n))
    (∑ j ∈ range (2*n), (1-triadEfficiency K V (q (j+1)) (q j))) ∈
      Icc (1/(128*(2*(n:ℝ)))) (c/(2*(n:ℝ))) := by
  obtain ⟨_,_,start,cross,_⟩ := triad_stair_at hn
  let q := triadStairMode n
  let K := frequency (q (2*n))
  have len : 0 < 2*n := by omega
  constructor
  · have low := triad_octave_cost (v := fun _ => V) (fun _ => data) (fun _ => K)
      q len start cross.ge rule
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using low
  calc
    _ ≤ ∑ _j ∈ range (2*n), c/(2*(n:ℝ))^2 := by
      apply sum_le_sum
      intro j hj
      exact sub_le_comm.mp (edges j (mem_range.mp hj))
    _ = _ := by
      have pos : 0 < (n:ℝ) := by exact_mod_cast hn
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
      field_simp

theorem triad_stair_cost (rule : TriadComparableRule) {n : ℕ} (hn : 0 < n) :
    let q := triadStairMode n
    let K := frequency (q (2*n))
    let v := triadStairData n
    (∑ j ∈ range (2*n), (1-triadEfficiency K v (q (j+1)) (q j))) ∈
      Icc (1/(128*(2*(n:ℝ)))) (1/(2*(n:ℝ))) := by
  obtain ⟨data,_,_,_,forward⟩ := triad_stair_at hn
  exact triad_stair_range rule hn data (fun j hj => (forward j hj).2.2.2.2.2)

end PeriodicFlow
