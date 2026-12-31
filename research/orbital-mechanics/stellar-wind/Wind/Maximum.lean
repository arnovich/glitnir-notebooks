import Wind.Energy

/-!
# Equality in the energy bound

A positive physical radius and nonnegative radial speed make a comparison
of energy at fixed radius equivalent to a comparison of speeds. If equality
holds, the one-crossing result determines the entire history.
-/

noncomputable section
namespace Wind
open Set Real OrbitLoss

variable {T F Q b : ℝ} {q r p θ R P φ : ℝ → ℝ} {A B : ℝ × ℝ → ℝ}

/-- The system spends all its loss in a single saturated pulse,
allowing an arbitrary initial wait and final coast. -/
def Single (T F Q : ℝ) (q : ℝ → ℝ) : Prop :=
  ∃ b ∈ Icc 0 (F*T-Q), EqOn q (bursts F Q (0,b)) (Icc 0 T)

lemma Response.single_radius (g : Response T F Q A B) (h : Window T F Q)
    (n : Track T F q r p) (he : q T = Q) :
    ∃ b ∈ Icc 0 (F*T-Q), A (0,b) = r T := by
  have hh := left_mem_Icc.mpr h.loss.1
  obtain ⟨hl,hu,_⟩ := g.bounds h n he hh
  have hc : ContinuousOn (fun b => A (0,b)) (Icc 0 (F*T-Q)) :=
    (g.cont h).1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hb => ⟨hh,hb⟩)
  exact intermediate_value_Icc' (sub_nonneg.mpr h.capacity) hc
    (show r T ∈ Icc (A (0,F*T-Q)) (A (0,0)) from ⟨hl,hu⟩)

lemma Window.single_crossing (h : Window T F Q) (d : Capped T F id q)
    (he : q T = Q) (hb : b ∈ Icc 0 (F*T-Q)) :
    ∃ s ∈ Icc 0 T, (∀ t ∈ Icc 0 s, bursts F Q (0,b) t ≤ q t) ∧
      (∀ t ∈ Icc s T, q t ≤ bursts F Q (0,b) t) := by
  have l := d.unused (unit_sweep T)
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc h.duration.1 (l.continuous h.rate.le)
    (show b ∈ Icc (F*id 0-q 0) (F*id T-q T) by simpa [d.start,he] using hb)
  refine ⟨s,hs,?_,?_⟩
  · intro t hu
    have hk := (l.change hu.1 hu.2 hs.2).1
    have hi := ((d.restrict (hu.2.trans hs.2)).total (unit_sweep t) hu.1).1
    simp only [id_eq] at hk hs'
    exact max_le (min_le_of_left_le hi) (min_le_of_right_le (by simp only; linarith))
  · intro t hu
    have hk := (l.change hs.1 hu.1 hu.2).1
    simp only [id_eq] at hk hs'
    exact le_max_of_le_right (le_min ((sub_nonneg.mp (d.change
      (hs.1.trans hu.1) hu.2 le_rfl).1).trans he.le) (by simp only; linarith))

lemma replace_driver {f : ℝ → ℝ} (n : Newton T θ q r p) (he : EqOn q f (Icc 0 T)) :
    Newton T θ f r p :=
  ⟨n.turn,n.cr,n.cp,n.positive,n.r0,n.p0,n.dr,fun t h =>
    by rw [← he (Ioo_subset_Icc_self h)]; exact n.dp t h⟩

lemma energy_order {Q X u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    energy₂ Q X u ≤ energy₂ Q X v ∧ (energy₂ Q X u = energy₂ Q X v → u = v) := by
  unfold energy₂
  constructor
  · linarith [pow_le_pow_left₀ hu hv 2]
  · intro he
    nlinarith

/-- The largest energy is that of an undelayed full-rate ramp, independent
of the idle time in the prescribed window. Only one-pulse histories attain it. -/
theorem maximum (h : Window T F Q) (n : Track T F q r p) (he : q T = Q)
    (m : Newton (Q/F) φ (fun t => F*t) R P) :
    energy₂ Q (r T) (p T) ≤ energy₂ Q (R (Q/F)) (P (Q/F)) ∧
    (energy₂ Q (r T) (p T) = energy₂ Q (R (Q/F)) (P (Q/F)) ↔ Single T F Q q) := by
  obtain ⟨A,B,g⟩ := h.response
  obtain ⟨b,hb,hr⟩ := g.single_radius h n he
  obtain ⟨u,v,k,hu,_⟩ := g (0,b) ⟨left_mem_Icc.mpr h.loss.1,hb⟩
  obtain ⟨_,κ⟩ := k.physical
  have ha := hu.trans hr
  have hl := one_energy h hb κ m
  rw [ha] at hl
  obtain ⟨s,hs,h₁,h₂⟩ := h.single_crossing n.cap he hb
  have hv' := k.crossing n h.duration h.rate ha hs h₁ h₂
  have hh := energy_order (Q := Q) (X := r T) (n.outward h.duration) hv'
  refine ⟨hh.1.trans hl.le,?_,?_⟩
  · intro eq
    have heq := hh.2 (eq.trans hl.symm)
    exact ⟨b,hb,(k.crossing_eq n h.duration h.rate ha hs h₁ h₂ heq.ge).2.symm⟩
  · rintro ⟨c,hc,eq⟩
    obtain ⟨_,κ'⟩ := n.physical
    exact one_energy h hc (replace_driver κ' eq) m

end Wind
