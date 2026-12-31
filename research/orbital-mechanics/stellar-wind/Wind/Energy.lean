import Wind.Response

/-!
# Sliding a single pulse

A wait at the circular state changes only the initial angle. After a
full-rate pulse, energy is constant while the star retains the remaining
mass. Consequently all single pulses give exactly the same terminal energy.
-/

noncomputable section
namespace Wind
open Set Real OrbitLoss

variable {T F Q a b d : ℝ} {q r p θ R P φ : ℝ → ℝ}

lemma energy_cont (n : Newton T θ q r p) (Q : ℝ) :
    ContinuousOn (fun t => energy₂ Q (r t) (p t)) (Icc 0 T) := by
  have hn (t : ℝ) (h : t ∈ Icc 0 T) : r t ≠ 0 := (n.positive t h).ne'
  exact ((n.cp.pow 2).add (continuousOn_const.div (n.cr.pow 2)
    (fun t h => pow_ne_zero 2 (hn t h)))).sub (continuousOn_const.div n.cr hn)

lemma frozen_deriv (n : Newton T θ q r p) {t : ℝ} (ht : t ∈ Ioo 0 T) (Q : ℝ) :
    HasDerivAt (fun s => energy₂ Q (r s) (p s)) (2*p t*(q t-Q)/(r t)^2) t := by
  have hr := n.positive t (Ioo_subset_Icc_self ht)
  have dr := n.dr t ht
  convert (((n.dp t ht).pow 2).add ((hasDerivAt_const t (1:ℝ)).div (dr.pow 2)
    (pow_ne_zero 2 hr.ne'))).sub ((hasDerivAt_const t (2*(1-Q))).div dr hr.ne') using 1
  · rfl
  norm_num
  field_simp
  ring

lemma coast (n : Newton T θ q r p) (ha : 0 ≤ a) (hb : a ≤ b) (ht : b ≤ T)
    (h : ∀ t ∈ Ioo a b, q t = Q) :
    energy₂ Q (r b) (p b) = energy₂ Q (r a) (p a) := by
  have hc := (energy_cont n Q).mono (Icc_subset_Icc ha ht)
  have hd (t : ℝ) (hu : t ∈ Ioo a b) : HasDerivAt (fun s => energy₂ Q (r s) (p s)) 0 t := by
    simpa [h t hu] using frozen_deriv n (t := t) ⟨ha.trans_lt hu.1,hu.2.trans_le ht⟩ Q
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hc
    (f' := fun _ => 0) hd intervalIntegrable_const
  simpa [sub_eq_zero] using hh.symm

lemma initial_wait (n : Newton T θ q r p) (ha : a ∈ Icc 0 T)
    (h : ∀ t ∈ Ioo 0 a, q t = 0) : r a = 1 ∧ p a = 0 := by
  have hh := coast n le_rfl ha.1 ha.2 h
  rw [energy_coordinates,energy_identity,n.r0,n.p0] at hh
  norm_num [energy₂] at hh
  have hv : (r a)⁻¹ = 1 := by nlinarith [sq_nonneg (p a)]
  exact ⟨by simpa using hv,by nlinarith⟩

/-- A new time origin at the circular state gives a translated initial value problem. -/
lemma move_origin {f : ℝ → ℝ} (n : Newton T θ q r p) (ha : 0 ≤ a) (hd : a+d ≤ T)
    (hr : r a = 1) (hp : p a = 0) (h : ∀ t ∈ Icc 0 d, q (t+a) = f t) :
    Newton d (fun t => θ (t+a) - θ a) f (fun t => r (t+a)) (fun t => p (t+a)) := by
  have hc : ContinuousOn (fun t => t+a) (Icc 0 d) := continuousOn_id.add continuousOn_const
  have maps : MapsTo (fun t => t+a) (Icc 0 d) (Icc 0 T) := by
    intro t ht
    dsimp
    constructor <;> linarith [ht.1,ht.2]
  have inside {t : ℝ} (ht : t ∈ Ioo 0 d) : t+a ∈ Ioo 0 T := by
    constructor <;> linarith [ht.1,ht.2]
  refine ⟨⟨by simp,(n.turn.cont.comp hc maps).sub continuousOn_const,?_,fun _ _ => sq_nonneg _⟩,
    n.cr.comp hc maps,n.cp.comp hc maps,fun t ht => n.positive _ (maps ht),
    by simpa using hr,by simpa using hp,?_,?_⟩
  · intro t ht
    simpa using! ((n.turn.speed _ (inside ht)).comp t ((hasDerivAt_id' t).add_const a)).sub_const (θ a)
  · intro t ht
    simpa using! (n.dr _ (inside ht)).comp t ((hasDerivAt_id' t).add_const a)
  · intro t ht
    simpa [h t (Ioo_subset_Icc_self ht)] using!
      (n.dp _ (inside ht)).comp t ((hasDerivAt_id' t).add_const a)

lemma Window.active (h : Window T F Q) :
    Q/F ∈ Icc 0 (π/2) :=
  ⟨div_nonneg h.loss.1 h.rate.le,((div_le_iff₀ h.rate).mpr
    (show Q ≤ T*F by linarith [h.capacity])).trans h.duration.2⟩

lemma Window.full_cap (h : Window T F Q) : Capped (Q/F) F id (fun t => F*t) := by
  refine ⟨by simp,?_⟩
  intro s t _ hst _
  simp only [id_eq]
  rw [← mul_sub]
  exact ⟨mul_nonneg h.rate.le (sub_nonneg.mpr hst),le_rfl⟩

lemma Window.full_loss (h : Window T F Q) : F*(Q/F) = Q := mul_div_cancel₀ _ h.rate.ne'

lemma Window.full_track (h : Window T F Q) :
    ∃ θ r p, Newton (Q/F) θ (fun t => F*t) r p :=
  time_solution h.active h.rate.le h.full_cap (h.full_loss.trans_lt h.loss.2)

theorem one_energy (h : Window T F Q) (hb : b ∈ Icc 0 (F*T-Q))
    (n : Newton T θ (bursts F Q (0,b)) r p)
    (m : Newton (Q/F) φ (fun t => F*t) R P) :
    energy₂ Q (r T) (p T) = energy₂ Q (R (Q/F)) (P (Q/F)) := by
  let a := b/F
  let d := Q/F
  have ha : 0 ≤ a := div_nonneg hb.1 h.rate.le
  have hd : 0 ≤ d := h.active.1
  have hadd : d+a = (Q+b)/F := (add_div _ _ _).symm
  have ht : d+a ≤ T := hadd.trans_le ((div_le_iff₀ h.rate).mpr (by linarith [hb.2]))
  have hl := burst_legs h.rate (left_mem_Icc.mpr h.loss.1 : (0:ℝ) ∈ Icc 0 Q) hb.1
  have h₀ (s : ℝ) (hs : s ∈ Ioo 0 a) : bursts F Q (0,b) s = 0 := by
    exact (hl s).2.1 (by simpa [a] using Ioo_subset_Icc_self hs)
  have h₁ (s : ℝ) (hs : s ∈ Icc 0 d) : bursts F Q (0,b) (s+a) = F*s := by
    rw [(hl (s+a)).2.2.1 ⟨by simpa [a] using hs.1,by linarith [hs.2]⟩]
    have he : F*a=b := mul_div_cancel₀ _ h.rate.ne'
    linarith
  have h₂ (s : ℝ) (hs : s ∈ Ioo (d+a) T) : bursts F Q (0,b) s = Q :=
    (hl s).2.2.2 (hadd.ge.trans hs.1.le)
  obtain ⟨hr,hp⟩ := initial_wait n ⟨ha,by linarith⟩ h₀
  have hh := move_origin (f := fun t => F*t) n ha (by linarith : a+d ≤ T) hr hp h₁
  obtain ⟨_,hR,hP⟩ := hh.unique m h.active h.full_cap (h.full_loss.trans_le h.loss.2.le)
  have hr' : r (d+a) = R d := hR (right_mem_Icc.mpr hd)
  have hp' : p (d+a) = P d := hP (right_mem_Icc.mpr hd)
  rw [coast n (add_nonneg hd ha) ht le_rfl h₂,hr',hp']

end Wind
