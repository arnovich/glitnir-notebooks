import LipidTiming.Trajectory

/-! # Half retained, two different endpoints

A single displayed label has initial share 1/2 in both classes.
The rest is a single unnamed category. The source fraction rises
linearly from 1/5 to 4/5. Early and late arrival give different
endpoint shares even when both classes retain exactly one half. -/

namespace LipidTiming

theorem two_endpoints :
    ∃ g : Gap 0.5 (⟨fun _ : Unit => 0.5, fun _ => 0.5⟩ : Row Unit)
      ⟨fun _ => 0.475, fun _ => 0.525⟩,
      (g.Active ∧ g.Skew 3 ∧ g.Range 4) ∧
      (∀ t, g.z t () = 0.2 + 0.6*t) ∧
      (∀ t, g.pe.f t = 0.5 * (1.5 - t)) ∧ (∀ t, g.pg.f t = 0.5 * (0.5 + t)) := by
  let k := polyKernel (by norm_num : (1 : ℝ) < 3) 1 (by decide)
  obtain ⟨g, active, source, pe, pg⟩ := using_kernel k (r := 0.5) (H := 4)
    (x := ⟨fun _ : Unit => 0.5, fun _ => 0.5⟩)
    (y := ⟨fun _ => 0.475, fun _ => 0.525⟩)
    (u := fun _ => 0.2) (v := fun _ => 0.8)
    (by norm_num) (by norm_num [Interior, Inside])
    (by norm_num [Inside]) (by norm_num [Inside]) (by norm_num)
    (by rw [k.stop.2.2.1]; norm_num [reach])
    (by rw [k.stop.2.2.2]; norm_num [reach])
  refine ⟨g,active,?_,?_,?_⟩
  · intro t
    rw [source]
    ring
  · intro t
    rw [pe]
    change (1 - 0.5) * ((3 * (((↑(1:ℕ) : ℝ) + 1) * (1 - t)^1) + ((↑(1:ℕ) : ℝ) + 1) * t^1) / (3+1)) = _
    rw [Nat.cast_one]
    ring
  · intro t
    rw [pg]
    change (1 - 0.5) * ((3 * (((↑(1:ℕ) : ℝ) + 1) * t^1) + ((↑(1:ℕ) : ℝ) + 1) * (1 - t)^1) / (3+1)) = _
    rw [Nat.cast_one]
    ring

end LipidTiming
