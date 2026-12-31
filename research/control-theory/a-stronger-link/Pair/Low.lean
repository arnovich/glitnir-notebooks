import Pair.Drives
import Pair.Return

/-! # Small equal budgets attain their envelope in the limit

When h=F/2 and r=g+h lie below the matching line r=K, shooting supplies
finite continuous pulses. Their initial discrepancy is controlled by the
terminal remainder h²−D(T)². -/

namespace Chain
open Set
noncomputable section

variable {g K T r h v η F : ℝ} {w : ℝ → Shoot.Point}

namespace Shoot.Shot

theorem initial_distance (q : Shot K T r h v w) (ht : 0 < T) (hr : 0 < r)
    (eq : g = r-h) (hit : w T 0 = r) :
    defect (reference w g r) (-T) = h*(h-w T 1)/r^2 := by
  simp [defect,reference,q.symmetric T (right_mem_Icc.mpr (neg_le_self ht.le)),
    mirror,hit,eq]
  field_simp
  linear_combination 2 * q.finish ht hit

theorem errors (q : Shot K T r h v w) (ht : 0 < T) (hh : 0 < h) (hr : h < r)
    (eq : g = r-h) (hit : w T 0 = r) (sl : h^2-(w T 1)^2 ≤ r^2*η^2) :
    defect (reference w g r) (-T) ≤ η^2 ∧
    (h/r-(reference w g r).y T)^2 ≤ η^2 := by
  have hr0 := hh.trans hr
  have hD := q.range ht hh hit
  constructor
  · rw [q.initial_distance ht hr0 eq hit]
    apply (div_le_iff₀ (by positivity)).mpr
    linear_combination sl + mul_nonneg hD.1 (sub_nonneg.mpr hD.2)
  · have H : h/r-(reference w g r).y T = (h-w T 1)/(2*r) := by
      simp only [reference,hit,eq]
      ring
    rw [H,div_pow]
    apply (div_le_iff₀ (by positivity)).mpr
    have d := sub_nonneg.mpr hD.2
    have dp := hD.1
    linear_combination 4 * sl + (3*h+5*w T 1) * d

end Shoot.Shot

/-- A finite window with a checked error guarantee. -/
theorem finite_shot (ht : 0 < T) (hh : 0 < h) (hr : h < r) (hk : r < K)
    (eq : g = r-h) (hη : 0 < η) (window : (3*K+r)*h ≤ (K-r)*T*r^2*η^2) :
    ∃ z ∈ joint g K (2*h) (2*h), (h/r)^2 - 4*η ≤ z := by
  obtain ⟨v,hv,w,q,hit⟩ := Shoot.hit_target ht hh hr hk
  have hD := q.range ht hh hit
  obtain ⟨hp,hs⟩ := q.continuous_drives ht
  obtain ⟨fp,fs⟩ := q.spends ht
  have wg := q.follows ht g
  have hg := eq.symm ▸ sub_pos.mpr hr
  obtain ⟨z,iz,hz⟩ := exists_motion (neg_le_self ht.le) g K hp hs
  have sl : h^2-(w T 1)^2 ≤ r^2*η^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr hk) ht)
    linear_combination q.slack ht hh hr hk hv hit + window
  obtain ⟨hl,hu⟩ := q.errors ht hh hr eq hit sl
  have hr0 := hh.trans hr
  have hcost := mul_le_mul_of_nonneg_left hD.2 (show (0:ℝ) ≤ 2 by norm_num)
  refine ⟨(z.y T)^2, ⟨-T,T,Shoot.pump w ht,Shoot.second w ht,z,neg_le_self ht.le,hp,hs,
    iz,hz,fp.trans_le hcost,fs.trans_le hcost,rfl⟩, ?_⟩
  exact reset_bound (neg_le_self ht.le) hg hη (by positivity) ((div_le_one hr0).mpr hr.le)
    wg hl hu iz hz

/-- Arbitrarily precise approach to the low-budget branch. -/
theorem small_witness (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (line : (F+2*g)*(F+2*g) < 4*K^2) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ joint g K F F, envelope g K F F - ε ≤ z := by
  let h := F/2
  let r := g+h
  let η := ε/4
  have hh : 0 < h := by unfold h; positivity
  have hr : h < r := by unfold r; linarith
  have hr0 := hh.trans hr
  have hk : r < K := by unfold r h; nlinarith only [line,hK,hg,hF]
  have hη : 0 < η := by unfold η; positivity
  let T := (3*K+r)*h/((K-r)*r^2*η^2)
  have hkr := sub_pos.mpr hk
  have ht : 0 < T := by unfold T; positivity
  have H := finite_shot ht hh hr hk (show g = r-h by unfold r; ring) hη
    (by unfold T; field_simp; exact le_rfl)
  have hc : envelope g K F F = (h/r)^2 := by
    rw [envelope,ite_eq_right line.not_ge]
    unfold r h
    field_simp
    ring
  rw [hc]
  rwa [show 2*h = F by unfold h; ring,show 4*η = ε by unfold η; ring] at H

end
end Chain
