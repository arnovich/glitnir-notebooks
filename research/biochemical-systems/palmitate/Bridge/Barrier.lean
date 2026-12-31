module

public import Bridge.SupplyBound
public import Bridge.Contact

/-!
Four inequalities for the LPA backlog are combined with four curved
bounds and eight supply bounds. The small time tilt avoids a strict
inequality requirement when both enzyme turnover rates vanish.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species Set

abbrev Test := Fin 4 ⊕ Fin 4 ⊕ (Fin 4 × Bool)

def margin (z : ℝ → X) : Test → ℝ → ℝ
  | .inl i => fun t => 349 + 0.0001*t - levelQ (z t) i
  | .inr (.inl i) => fun t => curveGap (z t) i
  | .inr (.inr (i,p)) => fun t => supplyGap (z t) i (if p then 1 else 0)

def Inside (t : ℝ) (z : ℝ → X) := ∀ j, 0 ≤ margin z j t

variable {z : ℝ → X} {t : ℝ} {i : Fin 4}

theorem levelQ_start (i : Fin 4) : levelQ start i = 0 := by
  fin_cases i <;> simp [levelQ, lag, warm, view, waiting, branch, Lu, Ls,
    S, U, boundBs, boundBu, boundDs, boundDu, start]

theorem margin_start (h0 : z 0 = start) (i : Test) : 0 < margin z i 0 := by
  have ha : stock start = 0 := by simp [stock, start]
  have hb : transferred start = 0 := by
    simp [transferred, ha, warm, State.P, view, start, Lu]
  rcases i with i | i | ⟨i,p⟩
  · norm_num [margin, h0, levelQ_start]
  · norm_num [margin, curveGap, h0, levelQ_start, ha, Ls, start, curve, baseCurve]
  · norm_num [margin, supplyGap, h0, levelQ_start, ha, hb, reserve, E_start,
      Ls, Lu, start, factor]

theorem Inside.cap (hi : Inside t z) (ht : t ∈ Icc 0 8000) (i : Fin 4) :
    levelQ (z t) i ≤ 350 := by
  have hm := hi (.inl i)
  unfold margin at hm
  linarith only [hm,ht.2]

theorem Inside.curve (hi : Inside t z) (i : Fin 4) : 0 ≤ curveGap (z t) i :=
  hi (.inr (.inl i))

theorem Inside.supply (hi : Inside t z) (i : Fin 4) (p : Bool) :
    0 ≤ supplyGap (z t) i (if p then 1 else 0) := hi (.inr (.inr (i,p)))

variable (hz : Phase 0 8000 z) (h0 : z 0 = start)

include hz h0 in
theorem margin_continuous (j : Test) : ContinuousOn (margin z j) (Icc 0 8000) := by
  intro t ht
  have h := hz.feasible h0 ht
  have hd := (hz t ht).2
  rcases j with i | i | ⟨i,p⟩
  · have hs := ((hasDerivWithinAt_id t (Icc 0 8000)).const_mul 0.0001).const_add 349
    exact (hs.sub (levelQ_deriv hd h i)).continuousWithinAt
  · exact (curveGap_deriv hd h i).continuousWithinAt
  · exact (supplyGap_deriv hd h i _).continuousWithinAt

include hz h0 in
theorem margin_rises (ht : t ∈ Icc 0 8000) (hi : Inside t z) (j : Test)
    (he : margin z j t = 0) : Rising (Icc 0 8000) (margin z j) t := by
  have h := hz.feasible h0 ht
  have hd := (hz t ht).2
  rcases j with i | i | ⟨i,p⟩
  · change 349 + 0.0001 * t - levelQ (z t) i = 0 at he
    have act : Active (z t) i := by
      intro k
      have hh := hi (.inl k)
      unfold margin at hh
      linarith only [he, hh]
    have hq : 349 ≤ levelQ (z t) i := by linarith only [ht.1, he]
    have hw : 890 ≤ stock (z t) := by
      by_contra! hsmall
      have hg := hi.curve i
      unfold curveGap at hg
      have hw₀ := stock_nonneg h.pos
      have hs := mul_nonneg (slope_bounds hw₀ hsmall.le).1 (Ls_nonneg h.pos)
      linarith only [hg, hs, hq, (curve_low hw₀ hsmall.le).2]
    have hr := h.rate_late act (by linarith only [hq]) hw
    have hs := ((hasDerivWithinAt_id t (Icc 0 8000)).const_mul 0.0001).const_add 349
    exact ⟨_, hs.sub (levelQ_deriv hd h i), by linarith only [hr]⟩
  · change curveGap (z t) i = 0 at he
    have act : Active (z t) i := by
      intro k
      have hh := hi.curve k
      unfold curveGap at he hh
      linarith only [he, hh]
    obtain ⟨p,hp⟩ := sign_exists (z t)
    have hE := (hz.E_bounds h0 ht hp).2
    have hbound : reserve (if p then 1 else 0) (z t) ≤ Ls (z t) - Lu (z t) + 280 := by
      unfold reserve
      linarith only [hE]
    have hh := hi.supply i p
    unfold supplyGap at hh
    exact ⟨_, curveGap_deriv hd h i, gap_rises h act (hi.cap ht i) hbound
      (by linarith only [hh]) he⟩
  · change supplyGap (z t) i (if p then 1 else 0) = 0 at he
    have act : Active (z t) i := by
      intro k
      have hh := hi.supply k p
      unfold supplyGap at he hh
      linarith only [he, hh]
    have hp := sign_minimum (i := i) h p (fun q => he.trans_le (hi.supply i q))
    exact ⟨_, supplyGap_deriv hd h i _, hz.supply_rises h0 ht hp act (hi.cap ht i) he⟩

include hz h0 in
theorem Phase.inside (ht : t ∈ Icc 0 8000) : Inside t z := by
  have hh := first_contact (margin z) (margin_continuous hz h0) (margin_start h0)
    (fun _ hs => margin_rises hz h0 hs) t ht
  exact fun j => (hh j).le

include hz h0 in
theorem Phase.backlog (ht : t ∈ Icc 0 8000) (i : Fin 4) : levelQ (z t) i ≤ 350 :=
  (hz.inside h0 ht).cap ht i

include hz h0 in
theorem Phase.lpa_bound (ht : t ∈ Icc 0 8000) : (warm (z t)).L ≤ 503 := by
  have h := hz.feasible h0 ht
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (levelQ (z t)) Finset.univ_nonempty
  have act : Active (z t) i := fun j => hi j (Finset.mem_univ _)
  unfold warm
  rw [partition_L]
  linarith only [(h.L_bounds act).2.1, hz.backlog h0 ht i]

end Bridge
