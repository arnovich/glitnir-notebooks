import SAIF.EndpointData

/-! # Two brackets of width 0.0001 -/

namespace SAIF.Tube.Strip

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem early_lower : (endpoint 3467 false).claim (initial false) := by
  apply endpoint_bound
  · decide +kernel
  · decide +kernel

theorem early_upper : (endpoint 3468 true).claim (initial false) := by
  apply endpoint_bound
  · decide +kernel
  · decide +kernel

theorem late_lower : (endpoint 3435 false).claim (initial true) := by
  apply endpoint_bound
  · decide +kernel
  · decide +kernel

theorem late_upper : (endpoint 3436 true).claim (initial true) := by
  apply endpoint_bound
  · decide +kernel
  · decide +kernel

end SAIF.Tube.Strip
