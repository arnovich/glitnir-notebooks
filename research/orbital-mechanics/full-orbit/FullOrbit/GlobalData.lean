import FullOrbit.PathChart

/-! The two comparison statements needed for continuation. The chart
uses angular switches. The boundary condition uses physical histories. -/

noncomputable section
namespace FullOrbit
open Set Real Wind OrbitLoss

def PrefixRule (F : ℝ) : Prop :=
  ∀ {L : ℝ} {V : Set S} {k : S → S},
    (∀ w ∈ V, ∃ A : Arc L, ChartPoint F w A ∧ k w = (A.t L,A.x L,A.p L,A.q L)) →
      PrefixInjective V k

def BoundaryRule (F : ℝ) : Prop :=
  ∀ {T Q : ℝ} {z : Choice} {q θ r p φ R P : ℝ → ℝ},
    T ∈ Ico 0 (2*π) → Q ∈ Ico 0 1 → z ∈ parameters T F Q →
    (¬ ∃ w : S, Interior T F w ∧ mass F w = Q ∧ choice F w = z) →
    Capped T F id q → q T = Q → Newton T θ q r p → Newton T φ (pulse F Q z) R P →
    R T = r T → P T = p T → φ T = θ T → EqOn q (pulse F Q z) (Icc 0 T)

namespace Global
open Chart

variable {T F Q : ℝ} {q θ r p : ℝ → ℝ} {z : Choice}

/-- Physical cap for any permitted pair of pulses on an arbitrary window. -/
theorem cap (hf : 0 < F) (hz : z ∈ parameters T F Q) :
    Capped T F id (pulse F Q z) := by
  refine ⟨HalfOrbit.wait hz hz.1.1,?_⟩
  intro s t _ hst _
  rw [id_eq,id_eq,pulse_pos hf hz,pulse_pos hf hz]
  have hx := mul_nonneg hf.le (sub_nonneg.mpr hst)
  have hy := mul_le_mul_of_nonneg_left (sub_le_sub_right hst z.1) hf.le
  constructor
  · exact sub_nonneg.mpr (max_le_max le_rfl (max_le_max (min_le_min le_rfl hy)
      (min_le_min le_rfl (sub_le_sub_right hy _))))
  rw [sub_le_iff_le_add,add_comm (F * _),bursts,bursts,← max_add_add_right,
    ← max_add_add_right,← min_add_add_right,← min_add_add_right]
  exact max_le_max (le_add_of_nonneg_right hx)
    (max_le_max (min_le_min (le_add_of_nonneg_right hx) (by linarith))
      (min_le_min (le_add_of_nonneg_right hx) (by linarith)))

def shot (T Q : ℝ) (θ r p : ℝ → ℝ) : Observation :=
  ((T,(r T)⁻¹,p T,Q),θ T)

def outputs (F : ℝ) : Set Observation :=
  {y | DelayedPulses y.1.1 F y.1.2.2.2 (y.1.2.1)⁻¹ y.1.2.2.1 y.2}

lemma shot_mem : shot T Q θ r p ∈ outputs F ↔ DelayedPulses T F Q (r T) (p T) (θ T) := by
  simp [shot,outputs]

def bounded (T F Q : ℝ) : Set Observation :=
  {y | y ∈ outputs F ∧ y.1.1 ∈ Icc 0 T ∧ y.1.2.2.2 ∈ Icc 0 Q}

lemma congr_newton {u : ℝ → ℝ} (n : Newton T θ q r p) (e : EqOn q u (Icc 0 T)) :
    Newton T θ u r p := by
  refine {n with dp := ?_}
  intro t ht
  rw [← e (Ioo_subset_Icc_self ht)]
  exact n.dp t ht

end Global
end FullOrbit
