import PeriodicFlow.CrowdWeak

open PeriodicFlow

example (N : ℝ) (u : ℝ → Spectrum) (t : ℝ) {α : ℝ} (ha : 0 ≤ α) :
    let V := velocity frequency (u t)
    fanAbs N (crowdWeak α V) V ≤ 27 * α * residenceViscosity N u t :=
  crowd_weak N u t ha

example (N : ℝ) (u : ℝ → Spectrum) (t : ℝ) :
    let V := velocity frequency (u t)
    fanAbs N (crowdWeak (1/108) V) V ≤ residenceViscosity N u t / 4 := by
  intro V
  exact (crowd_weak N u t (by norm_num : (0:ℝ) ≤ 1/108)).trans_eq (by ring)

example (N : ℝ) (u : ℝ → Spectrum) (t : ℝ) :
    let V := velocity frequency (u t)
    fanAbs N (crowdWeak 0 V) V = 0 := by
  intro V
  exact le_antisymm (by simpa using crowd_weak N u t (le_refl 0)) (fanAbs_nonneg _ _ _)

example (V : Spectrum) (k q : RefGrid) {α : ℝ} (out : crowdPositive V k q)
    (tie : fanWork V k q = α * frequency k * ‖V k‖ ^ 2) :
    crowdWeak α V k q :=
  ⟨out,tie.le⟩

#print axioms crowd_weak
