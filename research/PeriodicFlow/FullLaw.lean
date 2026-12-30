import PeriodicFlow.FullAccept
import PeriodicFlow.FullReject

/-! The minimum order for the actual residual on one global Duhamel path.
The lower bound allows any finite subdivision, the upper bound uses a single tail. -/
noncomputable section
namespace PeriodicFlow
open Real Filter Topology

theorem full_minimum : ∀ᶠ a : ℝ in atTop, FullPass a (minimumOrder (FullPass a)) := by
  filter_upwards [full_accept 2 (by norm_num)] with a h
  exact (minimumOrder_spec ⟨_,h⟩).1

theorem full_law :
    Tendsto (fun a => (minimumOrder (FullPass a) : ℝ) / fullScale a) atTop (𝓝 1) :=
  minimum_order_law full_scale_limit full_reject full_accept

end PeriodicFlow
