import PeriodicFlow.LogPackBalance

/-! Stop a single trajectory at its first contact with a prescribed
height. A larger initial value already pays the target charge. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def packStart (d : ℝ) := Real.log 10000 + Real.log (1+d) + 500*d

theorem pack_start_mono {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) :
    packStart a ≤ packStart b := by
  unfold packStart
  have cmp := Real.log_le_log (by positivity : 0 < 1+a) (add_le_add_right ab 1)
  linarith only [cmp,ab]

theorem pack_contact {y : ℝ → ℝ} {a s t : ℝ} (c : ContinuousOn y (Icc s t))
    (st : s ≤ t) (low : y s ≤ a) (high : a ≤ y t) :
    ∃ r ∈ Icc s t, y r = a ∧ ∀ x ∈ Icc s r, y x ≤ a := by
  obtain ⟨x,mem,hit⟩ := intermediate_value_Icc st c ⟨low,high⟩
  have comp : IsCompact (Icc s t ∩ y ⁻¹' {a}) :=
    isCompact_Icc.of_isClosed_subset (c.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  obtain ⟨r,first⟩ := comp.exists_isLeast ⟨x,mem,hit⟩
  refine ⟨r,first.1.1,first.1.2,?_⟩
  intro z hz
  by_contra! over
  have sub := Icc_subset_Icc (le_refl s) (hz.2.trans first.1.1.2)
  obtain ⟨w,hw,eq⟩ := intermediate_value_Icc hz.1 (c.mono sub) ⟨low,over.le⟩
  have zw := hz.2.trans (first.2 ⟨sub hw,eq⟩)
  exact over.ne' ((congrArg y (le_antisymm zw hw.2)).trans eq)

theorem pack_reach {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T s t H : ℝ}
    (rule : LogPackRule) (absorb : TriadAbsorbRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T)
    (hh : 0 < H) (hn : H ≤ (2:ℝ)^n) (hit : H ≤ 10000*(1+viscRate (2^n) u t)) :
    Real.log H ≤ packStart (viscRate (2^n) u s) + 500 * (∫ x in s..t, triadPrefix H u H x) := by
  let D := viscRate (2^n) u
  let y := fun x => 10000*(1+D x)
  have nn (x : ℝ) : 0 ≤ D x := visc_rate_nonneg _ _ _
  have log (x : ℝ) (high : H ≤ y x) : Real.log H ≤ Real.log 10000 + Real.log (1+D x) := by
    have pos := nn x
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log hh high
  have sub : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc hs ht
  have cont : ContinuousOn y (Icc s t) :=
    continuousOn_const.mul (continuousOn_const.add ((visc_rate_cont cut).mono sub))
  have cost := ((triad_prefix_cont_at cut H H).mono sub).intervalIntegrable_of_Icc
    (μ := volume) st
  change Real.log H ≤ packStart (D s) + _
  unfold packStart
  rcases le_total H (y s) with paid|start
  · have nonneg := intervalIntegral.integral_nonneg (μ := volume) st
      (fun r _ => triad_prefix_nonneg H u H r)
    linarith only [log s paid,nn s,nonneg]
  obtain ⟨r,mem,eq,before⟩ := pack_contact cont st start hit
  have hk : 1 ≤ H/2 := by unfold y at start; linarith only [nn s,start]
  have low (x : ℝ) (hx : x ∈ Icc s r) : 5000*(1+D x) ≤ H/2 := by
    have under := before x hx
    unfold y at under
    linarith only [under]
  have charge := pack_balance rule absorb cut data hs mem.1 (mem.2.trans ht) hk
    (by linarith : 2*(H/2) ≤ H) hn low
  have whole := intervalIntegral.integral_mono_interval le_rfl mem.1 mem.2
    (Filter.Eventually.of_forall (triad_prefix_nonneg H u H)) cost
  have last := log r eq.ge
  unfold D at last ⊢
  linarith only [last,charge,whole]

end PeriodicFlow
