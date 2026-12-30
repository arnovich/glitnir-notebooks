import MissingBit.Gap
import MissingBit.Solutions
import MissingBit.Upstream

/-! # The obstruction for a common production schedule

If both histories stayed in range, the unloaded
metabolite could exceed the loaded one by at most 0.4.
The two histories may start the window anywhere in the band.
-/

namespace MissingBit
open Set

variable {α τ : ℝ} {x₀ : State} {v : ℝ → ℝ} {x y : ℝ → State}

/-- In three time units the required gain exceeds the available 0.8. -/
theorem incompatible (p : Plant) (hi : Initial x₀) (hα : α ∈ Icc (1881 / 2000) (101 / 100))
    (hτ : τ ∈ Icc 1 2) (hv : Schedule v)
    (hx : Run p (load α τ false) (fixed v) x₀ x)
    (hy : Run p (load α τ true) (fixed v) x₀ y) :
    ∃ t ∈ Icc (4 : ℝ) 7, x t 3 ∉ Icc (4 / 5) (6 / 5) ∨ y t 3 ∉ Icc (4 / 5) (6 / 5) := by
  have hd := demand_load hα τ false
  have he := demand_load hα τ true
  have py := hy.bounds he hv.policy hi
  have eq := common_upstream p hd hv.policy hx.toIntegralSolution hy.toIntegralSolution
    (hx.bounds hd hv.policy hi) py
  by_contra! band
  have balance := (hx.toIntegralSolution.coord 3).add ((hy.toIntegralSolution.coord 3).mul (-1))
  have h4 : (4 : ℝ) ∈ horizon := by norm_num [horizon]
  have h7 : (7 : ℝ) ∈ horizon := by norm_num [horizon]
  have gain := balance.gain (δ := 19413 / 65000) h4 h7 (by norm_num) (by
    intro t ht
    have window := band t (Ioo_subset_Icc_self ht)
    have ht' : t ∈ horizon := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hs, _, hE⟩ := eq t ht'
    have past : τ ≤ t := by linarith [ht.1, hτ.2]
    simpa [rhs, fixed, load, past, sub_eq_add_neg] using
      gap_rate p hα.1 (v t) (x t) (y t) hs hE (py t ht') window.1.2 window.2.1)
  have at4 := band 4 (by norm_num)
  have at7 := band 7 (by norm_num)
  linarith [at4.1.1, at4.2.2, at7.1.2, at7.2.1]

end MissingBit
