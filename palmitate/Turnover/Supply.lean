module

public import Turnover.Pointwise

/-! How much net input must the clamp replace? Count one acyl chain in a
bound complex or LPA, two in PA and two per newly formed PL. -/

@[expose] public section
noncomputable section
namespace Turnover
open Set

variable {a b : ℝ} {z : ℝ → State}

/-- A derivative test on the whole window, including a zero-length window. -/
theorem decreasing {f q : ℝ → ℝ}
    (d : ∀ s ∈ Icc a b, HasDerivWithinAt f (q s) (Icc a b) s)
    (bound : ∀ s ∈ Icc a b, q s ≤ 0) (t : ℝ) (ht : t ∈ Icc a b) : f t ≤ f a := by
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun s hs => (d s hs).continuousWithinAt)
    (fun s hs => (d s (interior_subset hs)).mono interior_subset)
    (fun s hs => bound s (interior_subset hs)) ha ht ht.1

/-- Total PL production cannot exceed PlsB turnover plus precursor drawdown. -/
theorem production_upper (hz : Balance z (Icc a b)) (hd : Clamped z (Icc a b))
    (hi : Initial (z a)) (t : ℝ) (ht : t ∈ Icc a b) :
    (z t).G - (z a).G ≤ 1.504 * (t-a) + (z a).L + (z a).P - 6.86 := by
  have d (s) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (fun y => (z y).G + (z y).P + (z y).L - 1.504 * y)
        ((z s).B - 1.504) (Icc a b) s :=
    ((((hz.dG s hs).add (hz.dP s hs)).add (hz.dL s hs)).sub
      ((hasDerivWithinAt_id s _).const_mul 1.504)).congr_deriv (by ring)
  have h := decreasing d (fun s hs => sub_nonpos.mpr (B_ceiling hz hd hi s hs)) t ht
  linarith only [h, PA_floor hz hd hi t ht, State.L_nonneg _ (hz.physical t ht)]

def State.acyl (x : State) := x.b + x.c + x.L + 2 * x.P

/-- A primitive of net acyl association, including signed returns. -/
def State.used (x : State) := x.acyl + 2 * x.G

theorem acyl_nonneg {x : State} (hx : x.Physical) : 0 ≤ x.acyl := by
  unfold State.acyl
  linarith only [hx.b, hx.c, State.L_nonneg _ hx, State.P_nonneg _ hx]

theorem acyl_initial {x : State} (hx : x.Physical) (hi : Initial x) :
    x.acyl ≤ 55.85 := by
  have hb := hx.b_le
  have hc := hx.c_le
  unfold eB at hb
  unfold eC at hc
  unfold State.acyl
  linarith only [hb, hc, hi.L, hi.P.2]

theorem net_donors (hz : Balance z (Icc a b)) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => (z s).used)
      ((z t).netB + (z t).netC) (Icc a b) t :=
  (((((hz.db t ht).add (hz.dc t ht)).add (hz.dL t ht)).add
    ((hz.dP t ht).const_mul 2)).add ((hz.dG t ht).const_mul 2)).congr_deriv (by ring)

/-- In an alternative balance with no replenishment, all free donors
are charged to a finite reserve F. No clamp is assumed. -/
theorem finite_limit (hz : Balance z (Icc a b)) {F : ℝ → ℝ}
    (df : ∀ s ∈ Icc a b, HasDerivWithinAt F (-((z s).netB + (z s).netC)) (Icc a b) s)
    (t : ℝ) (ht : t ∈ Icc a b) (hf : 0 ≤ F t) :
    2 * ((z t).G - (z a).G) ≤ F a + (z a).acyl := by
  have d (s) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (fun y => F y + (z y).used) 0 (Icc a b) s :=
    ((df s hs).add (net_donors hz s hs)).congr_deriv (by ring)
  have h := decreasing (q := fun _ => 0) d (fun _ _ => le_rfl) t ht
  unfold State.used at h
  linarith only [h, hf, acyl_nonneg (hz.physical t ht)]

/-- G minus the stock change counts removal. -/
theorem removal_balance (hz : Balance z (Icc a b)) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => (z s).G - (z s).W) (z t).removal (Icc a b) t :=
  ((hz.dG t ht).sub (hz.dW t ht)).congr_deriv (by ring)

end Turnover
