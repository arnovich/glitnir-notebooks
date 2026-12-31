module

public import Bridge.Barrier

/-!
Two measures of progress. Each is total PL adjusted by a multiple of
the saturated-chain imbalance. Their weighted mean is total PL.
Their derivatives isolate complementary parts of the PA output.
-/
@[expose] public section
noncomputable section
namespace Bridge
open Turnover Set

def zs (x : X) := stock x - ratio / 2 * imbalance x
def zu (x : X) := stock x + imbalance x / 2

def js (x : X) := (1+ratio) * (Jk .ss x + Jk .mixed x / 2)
def ju (x : X) := (1+rho) * (Jk .uu x + Jk .mixed x / 2)

def lsCost (x : X) :=
  (1 + ratio / 2) * Ls x + Lu x / 2 + ratio / 2 * branch x

def luCost (x : X) :=
  (Lu x - rho * Ls x - branch x) / (1 - rho)

variable {x : X} {t : ℝ} {I : Set ℝ} {z : ℝ → X}

theorem progress_stock (x : X) : zs x + ratio * zu x = (1 + ratio) * stock x := by
  unfold zs zu
  ring

theorem progress_floor {s u : ℝ} (hs : s ≤ zs x) (hu : u ≤ zu x) (ho : s ≤ u) :
    (2*s + 5*u)/7 ≤ stock x := by
  have he := progress_stock x
  unfold ratio at he
  linarith only [hs, hu, ho, he]

theorem zs_deriv (hz : HasDerivWithinAt z (field (system 0) (z t)) I t)
    (hn : NoCoA (z t)) :
    HasDerivWithinAt (fun a => zs (z a)) (js (z t) - growth * stock (z t)) I t := by
  apply ((stock_deriv hz).sub ((imbalance_deriv hz hn).const_mul (ratio/2))).congr_deriv
  unfold stockRate warm
  rw [J_sum, show (view 0 (z t) 0).removal = growth * stock (z t) from rfl]
  unfold imbalanceRate js rho ratio
  ring

theorem zu_deriv (hz : HasDerivWithinAt z (field (system 0) (z t)) I t)
    (hn : NoCoA (z t)) :
    HasDerivWithinAt (fun a => zu (z a)) (ju (z t) - growth * stock (z t)) I t := by
  apply ((stock_deriv hz).add ((imbalance_deriv hz hn).div_const 2)).congr_deriv
  unfold stockRate warm
  rw [J_sum, show (view 0 (z t) 0).removal = growth * stock (z t) from rfl]
  unfold imbalanceRate ju
  ring

theorem progress_s (x : X) :
    inventory x - zs x = lsCost x + (1+ratio) * (Pk .ss x + Pk .mixed x/2) := by
  unfold inventory warm zs imbalance lsCost branch
  rw [P_sum, partition_L, total_tag]
  unfold rho ratio
  ring

theorem progress_u (x : X) :
    inventory x - zu x =
      luCost x + rho / (1-rho) * (zu x - zs x) +
        (1+rho)/(1-rho) * (Pk .uu x - Pk .ss x) := by
  unfold inventory warm zu zs imbalance luCost branch
  rw [P_sum, partition_L, total_tag]
  unfold rho ratio
  ring

theorem progress_u_simple (x : X) :
    inventory x - zu x =
      (Ls x - branch x)/2 + (1 + rho/2) * Lu x +
        (1+rho) * (Pk .uu x + Pk .mixed x/2) := by
  unfold inventory warm zu imbalance branch
  rw [P_sum, partition_L, total_tag]
  ring

theorem waiting_at {q : ℝ} (hh : ∀ i, levelQ x i ≤ q) :
    Ls x + 0.47 * Lu x + branch x ≤ q ∨ Lu x < 0 := by
  by_cases hu : 0 ≤ Lu x
  · have hs : waiting x ≤ q := hh 0
    have hr : 0.3998 ≤ rho := by norm_num [rho, ratio]
    unfold waiting at hs
    exact Or.inl (by linarith only [hs, hu, mul_le_mul_of_nonneg_right hr hu])
  · exact Or.inr (lt_of_not_ge hu)

theorem cost_s (h : Feasible x) {q : ℝ} (hh : ∀ i, levelQ x i ≤ q) :
    lsCost x ≤ 2.251*q+20 := by
  have hl := Lu_nonneg h.pos
  have hs := (waiting_at hh).resolve_right (not_lt.mpr hl)
  have he : 1.4*Lu x ≤ q := hh 2
  unfold lsCost ratio
  linarith only [hs, hl, he, h.branch_bounds.1]

theorem cost_u (h : Feasible x) {q σ : ℝ} (ht : 0 ≤ q) (ha : σ ≤ 0.55)
    (hh : ∀ i, levelQ x i ≤ q + σ * Ls x) :
    luCost x ≤ 1.191*q+33.4 := by
  have hu : 1.4*Lu x ≤ q+σ*Ls x := hh 2
  have hl := Ls_nonneg h.pos
  unfold luCost rho ratio
  ring_nf
  linarith only [hu, ht, hl, mul_le_mul_of_nonneg_right ha hl, h.branch_bounds.1]

theorem cost_350 (h : Feasible x) (hh : ∀ i, levelQ x i ≤ 350) :
    lsCost x ≤ 808 ∧ luCost x ≤ 451 := by
  have hs := cost_s h hh
  have hu := cost_u h (q := 350) (σ := 0) (by norm_num) (by norm_num)
    (by simpa using hh)
  constructor <;> linarith only [hs,hu]

end Bridge
