import PeriodicFlow.TriadShape
open PeriodicFlow

example {v : Spectrum} (phys : PhysicalData v) {K : ℝ} {k q : RefGrid}
    (high : 99/100 < triadEfficiency K v k q) :
    3*(frequency k * frequency q) < 7*triadAltitude k q^2 ∧
    7*triadAltitude k q^2 < 4*(frequency k * frequency q) :=
  triad_near_shape triad_shape_rule phys high

example {k q l : RefGrid} (step : l-k = k-q) :
    triadAltitude l k ≤ triadAltitude k q :=
  triad_altitude_step step

#print axioms triad_shape_rule
#print axioms triad_near_shape
#print axioms triad_altitude_step
