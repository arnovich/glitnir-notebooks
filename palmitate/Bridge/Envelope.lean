module

public import Bridge.High
public import Bridge.LowProfiles
public import Bridge.RecoveryBound
public import Bridge.Pieces

/-! A joint region for precursor inventory, saturated and unsaturated
progress, and the four backlog observables. -/
@[expose] public section
noncomputable section
namespace Bridge
open Turnover Set Filter Topology

abbrev Face := Unit ⊕ Bool ⊕ Fin 4

def slack : Face → X → ℝ
  | .inl _ => fun x => 2740 - inventory x
  | .inr (.inl true) => fun x => zs x - goalS (inventory x)
  | .inr (.inl false) => fun x => zu x - goalU (inventory x)
  | .inr (.inr i) => fun x => allowanceAt x (max (inventory x) 2000) - levelQ x i

def Enclosed (x : X) := ∀ j, 0 ≤ slack j x

variable {x : X} {t : ℝ} {i : Fin 4} {z : ℝ → X}

theorem Enclosed.total (e : Enclosed x) : inventory x ≤ 2740 :=
  sub_nonneg.mp (e (.inl ()))

theorem Enclosed.s (e : Enclosed x) : goalS (inventory x) ≤ zs x :=
  sub_nonneg.mp (e (.inr (.inl true)))

theorem Enclosed.u (e : Enclosed x) : goalU (inventory x) ≤ zu x :=
  sub_nonneg.mp (e (.inr (.inl false)))

theorem Enclosed.backlog (e : Enclosed x) (hi : 2000 ≤ inventory x) (i : Fin 4) :
    levelQ x i ≤ allowanceAt x (inventory x) := by
  have he := e (.inr (.inr i))
  simpa only [slack, max_eq_left hi, sub_nonneg] using he

theorem Enclosed.upper (e : Enclosed x) (hi : 2000 ≤ inventory x) :
    highW (inventory x) ≤ stock x := by
  have hs := e.s
  have hu := e.u
  rw [goalS_right hi] at hs
  rw [goalU_right hi] at hu
  exact progress_floor hs hu (high_profile hi (by linarith only [e.total])).order

theorem Enclosed.no_gain (e : Enclosed x) (h : Feasible x) (hc : inventory x = 2740) :
    (warm x).B < (warm x).removal := by
  have he := e.upper (by linarith only [hc])
  rw [hc] at he
  have hv : 0 ≤ highW 2740 := by norm_num [highW,highS,highU,scale]
  apply lt_of_le_of_lt (h.fast hv he)
  change _ < growth * stock x
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left he (by norm_num [growth]))
  norm_num [fastB,highW,highS,highU,scale,growth]

theorem slack_start (j : Face) : 0 < slack j start := by
  have h : inventory start = 0 := by
    simp [inventory,stock,warm,view,State.L,State.P,start]
  have hi : imbalance start = 0 := by
    simp [imbalance,total_tag,Pk,part,S,U,Ls,Lu,boundBs,boundBu,boundDs,boundDu,start]
  rcases j with h' | (_|_) | i <;>
    norm_num [slack, h, goalS, goalU, lowS, lowA, lowB, lowU, zs, zu, hi,
      stock, allowanceAt, remaining, scale, Ls, start, levelQ_start]

theorem slack_continuous (hz : Phase 0 8000 z) (h0 : z 0 = start) (j : Face) :
    ContinuousOn (fun a => slack j (z a)) (Icc 0 8000) := by
  intro t ht
  have h := hz.feasible h0 ht
  have hd := (hz t ht).2
  have hc := (inventory_deriv hd).continuousWithinAt
  rcases j with _ | (_|_) | i
  · exact continuousWithinAt_const.sub hc
  · exact (zu_deriv hd h.absent).continuousWithinAt.sub
      (goalU_continuous.continuousAt.comp_continuousWithinAt hc)
  · exact (zs_deriv hd h.absent).continuousWithinAt.sub
      (goalS_continuous.continuousAt.comp_continuousWithinAt hc)
  · have hm := hc.max (continuousWithinAt_const (b := (2000 : ℝ)))
    have hr := (remaining_deriv _).continuousAt.comp_continuousWithinAt hm
    have hf := (fraction_deriv _).continuousAt.comp_continuousWithinAt hm
    have hl := (Ls_deriv hd h.absent).continuousWithinAt
    exact (hr.add (hf.mul hl)).sub (levelQ_deriv hd h i).continuousWithinAt

end Bridge
