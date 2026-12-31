import Reversal.Coast

/-!
# Changing only the order of stellar mass loss reverses the energy sign

Use the normalized, initially circular Newton model. Observe at half the
initial period, with rate one over a total duration 3/5. The schedule
theorem gives the endpoints of both active intervals. The theorems
`short_first` and `long_first` give the signs for every solution. Once the
wind stops, `remains_bounded` and `escapes` describe the actual radius
for arbitrarily long observation times.
-/

noncomputable section
namespace Reversal
open Set Real OrbitLoss

/-- 15% then 45% gives negative orbital energy. Reversing the bursts
gives positive energy. The witnesses include the angular trajectories. -/
theorem reversal :
    (∃ θ r p, Newton π θ (wind (3/20)) r p ∧ energy₂ (3/5) (r π) (p π) < 0) ∧
    (∃ θ r p, Newton π θ (wind (9/20)) r p ∧ 0 < energy₂ (3/5) (r π) (p π)) := by
  obtain ⟨_,_,_,n⟩ := LongWind.exists_motion pi_pos.le (law (a := 3/20) (by norm_num))
  obtain ⟨_,_,_,m⟩ := LongWind.exists_motion pi_pos.le (law (a := 9/20) (by norm_num))
  exact ⟨⟨_,_,_,n,short_first n⟩,⟨_,_,_,m,long_first m⟩⟩

end Reversal
