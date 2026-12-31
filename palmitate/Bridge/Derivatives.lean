module

public import Bridge.Pools
public import Bridge.ExistenceColumns
public import Turnover.Supply

/-! Free plus occupied enzyme is conserved. Aggregating the actual
reaction columns gives five balance equations and the synthesis integral. -/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species Set

theorem conserve_B (d : ℝ) (x : X) :
    system d (coord freeB + group b) x = 0 := by
  rw [no_upstream]
  · simp [group, coord]
  · intro i
    cases i <;> simp [upstreamSpecies, group, coord]

theorem conserve_C (d : ℝ) (x : X) :
    system d (coord freeC + group c) x = 0 := by
  rw [no_upstream]
  · simp [group, coord]
  · intro i
    cases i <;> simp [upstreamSpecies, group, coord]

theorem drift_b (d g : ℝ) {x : X} (he : Totals x) :
    system d (group b) x = (view d x g).netB - (view d x g).B := by
  rw [no_upstream, ← sum_inB he, ← sum_outB]
  · simp [group, coord, sub_eq_add_neg]
  · intro i
    cases i <;> simp [upstreamSpecies, group, coord]

theorem drift_c (d g : ℝ) {x : X} (he : Totals x) :
    system d (group c) x = (view d x g).netC - (view d x g).C := by
  rw [no_upstream, ← sum_inC he, ← sum_outC]
  · simp [group, coord, sub_eq_add_neg]
  · intro i
    cases i <;> simp [upstreamSpecies, group, coord]

theorem drift_L (d g : ℝ) (x : X) :
    system d (group lpa) x = (view d x g).B - (view d x g).C := by
  rw [no_upstream, ← sum_outB, ← sum_outC]
  · simp [group, coord, sub_eq_add_neg]
  · intro i
    cases i <;> simp [upstreamSpecies, group, coord]

theorem drift_P (d g : ℝ) (x : X) :
    system d (group pa) x = (view d x g).C - (view d x g).J := by
  rw [no_upstream, ← sum_outC, ← sum_make]
  · simp [group, coord, sub_eq_add_neg]
  · intro i
    cases i <;> simp [upstreamSpecies, group, coord]

theorem drift_W (d g : ℝ) (x : X) :
    system d (group pl) x = (view d x g).J - (view d x g).removal := by
  rw [no_upstream, ← sum_make, ← sum_dilute]
  · simp [group, coord]
  · intro i
    cases i <;> simp [upstreamSpecies, group, coord]

/-- A physical solution in the original coordinates on one side of the event. -/
def Phase (d T : ℝ) (z : ℝ → X) : Prop :=
  ∀ t ∈ Icc 0 T, 0 ≤ z t ∧ HasDerivWithinAt z (field (system d) (z t)) (Icc 0 T) t

variable {d T : ℝ} {z : ℝ → X}

theorem Phase.conserved (hz : Phase d T z) (hd : 0 ≤ d) (w : X)
    (h : ∀ x, system d w x = 0) (t : ℝ) (ht : t ∈ Icc 0 T) :
    total w (z t) = total w (z 0) := by
  have der (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (fun u => total w (z u)) 0 (Icc 0 T) s := by
    simpa only [h] using (system_regular hd).deriv_total (hz s hs).2 w
  exact le_antisymm (decreasing der (fun _ _ => le_rfl) t ht)
    (neg_le_neg_iff.mp (decreasing (fun s hs => (der s hs).neg)
      (fun _ _ => by norm_num) t ht))

theorem Phase.totals (hz : Phase d T z) (hd : 0 ≤ d) (he : Totals (z 0))
    (t : ℝ) (ht : t ∈ Icc 0 T) : Totals (z t) := by
  have bh := hz.conserved hd _ (conserve_B d) t ht
  have ch := hz.conserved hd _ (conserve_C d) t ht
  simp only [total_add, total_group, total_coord] at bh ch
  exact ⟨bh.trans he.B, ch.trans he.C⟩

theorem start_totals : Totals start := by
  constructor <;> simp [start]

end Bridge
