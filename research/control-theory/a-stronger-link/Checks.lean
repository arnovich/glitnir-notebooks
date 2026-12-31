import UnequalNotebook
import Band.Window
import Contrast.Example
import Coupling.Interval
import Fast.Limit
import Rigidity.High
import Tilt.Sharp
import Strip.Exact

open Chain
#check Chain.unequal_gap
#check Chain.high_iff

example : ∃ U < envelope 3 4 2 6, ∀ z ∈ joint 3 4 2 6, z ≤ U := by
  apply Chain.unequal_gap <;> norm_num

example : ¬ IsLUB (joint 3 4 2 6) (envelope 3 4 2 6) := by
  rw [Chain.high_iff] <;> norm_num

#check Chain.asymmetric_sharp
example : ∃ (g K P S : ℝ), 0 < g ∧ 0 < K ∧ 0 < P ∧ P < S ∧
    IsLUB (joint g K P S) (P*S/((P+2*g)*(S+2*g))) := by
  obtain ⟨g,K,P,S,hg,hk,hp,hps,_,_,_,_,_,hu⟩ :=
    Chain.asymmetric_sharp (d := 1/100000) (by norm_num) (by norm_num)
  exact ⟨g,K,P,S,hg,hk,hp,hps,hu⟩

#check Chain.sharp_strip
example :
    let d : ℝ := ((2-24/1000000)*(4-24/1000000)-(2-28/1000000)*(4-28/1000000))*2 /
      ((2-24/1000000)*(4-24/1000000)+(2-28/1000000)*(4-28/1000000))
    let P : ℝ := 2-28/1000000
    let S : ℝ := 2-24/1000000
    IsLUB (joint 1 (Real.sqrt (4-d^2)) P S) (P*S/((P+2*1)*(S+2*1))) := by
  dsimp only
  apply Chain.sharp_strip <;> norm_num

example : ¬ IsLUB (joint 2 3 1 (16/5)) (envelope 2 3 1 (16/5)) := by
  rw [Chain.high_iff] <;> norm_num

#check Chain.fast_limit
#check Chain.fast_gap
open Filter Topology
example : Tendsto (fun K => sSup (joint 1 K 2 6)) atTop (𝓝 (1/3)) := by
  rw [← show Chain.fast_value 1 2 6 = 1/3 by norm_num [Chain.fast_value]]
  exact Chain.fast_limit (g := 1) (P := 2) (S := 6)
    (by norm_num) (by norm_num) (by norm_num)

example : ∀ᶠ K : ℝ in atTop, ∃ U < envelope 1 K 2 6, ∀ z ∈ joint 1 K 2 6, z ≤ U := by
  exact Chain.fast_gap (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#check Chain.coupling_lipschitz
#check Chain.optimal_couplings
#check Chain.optimal_compact
#check Chain.optimal_above
#check Chain.exact_interval

#check Chain.stronger_is_worse
example : (269/50:ℝ)^2 < 4*(1^2+(5/2)^2) ∧ (1/5:ℝ)^2 < 4*(1^2+(5/2)^2) := by
  norm_num
#check Chain.optimal_below
#check Chain.off_band

example : sSup (joint 1 (13/4) 1 5) < 1*5/((1+2*1)*(5+2*1)) := by
  apply Chain.off_band <;> norm_num [Set.mem_Ioo]

example : sSup (joint 1 (7/4) 5 1) < 5*1/((5+2*1)*(1+2*1)) := by
  apply Chain.off_band <;> norm_num [Set.mem_Ioo]

#check Chain.beyond
example : sSup (joint 1 50 (1/5) (269/50)) < 8/9*sSup (joint 1 (5/2) (1/5) (269/50)) := by
  exact Chain.beyond (by norm_num)
#check Chain.interior_optimum

#check Chain.cut_lower
#check Chain.slow_link
#check Chain.fast_link
#check Chain.transmission_peak
#check Chain.Band.Scale.support_bound
#check Chain.Grid.rectangle
#check Chain.optimal_strip
#check Chain.fast_value
#check Chain.fast_rate
#check Chain.fast_strict
