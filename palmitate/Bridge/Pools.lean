module

public import Bridge.Regular
public import Bridge.Upstream

/-! Exact projection of the 93 columns onto linear observables.
Net binding is positive in the direction of association. -/
@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species

def system (d : ℝ) : System := fun w x => upstream w x + downstream d w x

theorem system_regular {d : ℝ} (hd : 0 ≤ d) : Regular (system d) :=
  upstream_regular.add (downstream_regular hd)

def group {n : ℕ} (f : Fin n → Species) : X := fun s => ∑ i, coord (f i) s

theorem total_coord (i : Species) (x : X) : total (coord i) x = x i := by
  simp [total, coord]

theorem total_add (w v x : X) : total (w + v) x = total w x + total v x := by
  simp [total, add_mul, Finset.sum_add_distrib]

theorem total_group {n : ℕ} (f : Fin n → Species) (x : X) :
    total (group f) x = ∑ i, x (f i) := by
  simp only [total, group, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => total_coord (f i) x

def onB (x : X) := 1000 * x a16 + 50 * x u16 + 1000 * x a18 + 1000 * x u18

def onC (x : X) := kon * 0.05 * x a16 + kon * x u16 + kon * x u18 + kon * x u20

/-- g is the accumulated synthesis observable since the start of this phase. -/
def view (d : ℝ) (x : X) (g : ℝ) : State where
  donor := d
  otherB := onB x
  otherC := onC x
  b := ∑ i, x (b i)
  c := ∑ i, x (c i)
  l := fun j => x (lpa j)
  p := fun i => x (pa i)
  W := stock x
  G := g

/-- Equality of free plus occupied enzyme with the initial enzyme total. -/
structure Totals (x : X) : Prop where
  B : x freeB + (∑ i, x (b i)) = eB
  C : x freeC + (∑ i, x (c i)) = eC

theorem view_physical {x : X} {d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (he : Totals x) (g : ℝ) :
    (view d x g).Physical := by
  have ha : 0 ≤ x a16 := hx _
  have hu : 0 ≤ x u16 := hx _
  have hb : 0 ≤ x a18 := hx _
  have hv : 0 ≤ x u18 := hx _
  have hc : 0 ≤ x u20 := hx _
  refine ⟨hd, ?_, ?_, by change 0 ≤ ∑ i, x (b i); exact Finset.sum_nonneg fun i _ => hx (b i),
    by change 0 ≤ ∑ i, x (c i); exact Finset.sum_nonneg fun i _ => hx (c i), ?_, ?_,
    fun i => hx (lpa i), fun i => hx (pa i), stock_nonneg hx⟩
  · change 0 ≤ onB x
    unfold onB
    positivity
  · change 0 ≤ onC x
    unfold onC kon
    positivity
  · exact (le_add_of_nonneg_left (show 0 ≤ x freeB from hx _)).trans_eq he.B
  · exact (le_add_of_nonneg_left (show 0 ≤ x freeC from hx _)).trans_eq he.C

def inB (d : ℝ) (x : X) (i : Fin 6) := association (siteB i) d x * x freeB - 100 * x (b i)
def inC (d : ℝ) (x : X) (i : Fin 7) := association (siteC i) d x * x freeC - 100 * x (c i)
def outB (x : X) (i : Fin 6) := feedback x * x (b i)
def outC (x : X) (i : Fin 7) (j : Fin 4) := conversion x j * x (c i)

theorem bind_value (s : Site) (free occ : Species) (d : ℝ) (w x : X) :
    bind s free occ d w x =
      (w occ - w free - (s.src.substrates.map w).sum) *
        (association s d x * x free - 100 * x occ) := by
  simp only [bind, step, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
  ring

theorem no_upstream (d : ℝ) (w x : X) (h : ∀ i, upstreamSpecies i → w i = 0) :
    system d w x =
      (∑ i, (w (b i) - w freeB) * inB d x i) +
      (∑ i, (w (c i) - w freeC) * inC d x i) +
      (∑ i, (w freeB + w (lpa (siteB i).chain) - w (b i)) * outB x i) +
      (∑ i, ∑ j, (w freeC + w (pa (rowCol j (siteC i).chain)) - (w (c i) + w (lpa j))) *
        outC x i j) +
      (∑ i, (w (pl i) - w (pa i)) * synthesis x i) -
      ∑ i, w (pl i) * (growth * x (pl i)) := by
  have hb (i : Fin 6) : ((siteB i).src.substrates.map w).sum = 0 := by
    fin_cases i <;> simp [siteB, Origin.substrates, h a16 trivial, h u16 trivial,
      h a18 trivial, h u18 trivial]
  have hc (i : Fin 7) : ((siteC i).src.substrates.map w).sum = 0 := by
    fin_cases i <;> simp [siteC, Origin.substrates, h a16 trivial, h u16 trivial,
      h u18 trivial, h u20 trivial]
  have hr (o : Origin) : (o.returns.map w).sum = 0 := by
    cases o <;> simp [Origin.returns, h acp trivial]
  simp only [system, upstream_zero w x h, zero_add, downstream, bind_value, hb, hc, neg_zero,
    transferB, transferC, makePL, dilute, step, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hr, add_zero, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg,
    inB, inC, outB, outC]

theorem sum_inB {x : X} (he : Totals x) (d g : ℝ) : ∑ i, inB d x i = (view d x g).netB := by
  have h : ∑ i, association (siteB i) d x = 1000 * d + onB x := by
    simp [Fin.sum_univ_succ, siteB, association, Origin.level, onB]
    ring
  simp only [inB, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h, State.netB,
    State.assocB, view]
  rw [show eB - ∑ i, x (b i) = x freeB by linarith only [he.B]]

theorem sum_inC {x : X} (he : Totals x) (d g : ℝ) : ∑ i, inC d x i = (view d x g).netC := by
  have h : ∑ i, association (siteC i) d x = kon * 0.05 * d + onC x := by
    simp [Fin.sum_univ_succ, siteC, association, Origin.level, onC]
    ring
  simp only [inC, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h, State.netC,
    State.assocC, view, kon]
  rw [show eC - ∑ i, x (c i) = x freeC by linarith only [he.C]]

theorem sum_outB (x : X) (d g : ℝ) : ∑ i, outB x i = (view d x g).B := by
  simp only [outB, ← Finset.mul_sum, State.B, feedback, view]

theorem sum_outC (x : X) (d g : ℝ) : ∑ i, ∑ j, outC x i j = (view d x g).C := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [outC, conversion, ← Finset.mul_sum, view]
  ring

theorem sum_make (x : X) (d g : ℝ) : ∑ i, synthesis x i = (view d x g).J := rfl

theorem sum_dilute (x : X) (d g : ℝ) :
    ∑ i, growth * x (pl i) = (view d x g).removal := by
  rw [← Finset.mul_sum]
  rfl

end Bridge
