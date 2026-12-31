import Wind.Order

/-!
# One change of order decides the terminal speed

Suppose two cumulative histories are ordered one way before s and in
the opposite way afterwards. At matched terminal radius their final
speeds must be ordered in a specific way. Equality forces the entire
loss histories to coincide.
-/

noncomputable section
namespace Wind
open Set Real OrbitLoss

variable {T F : ℝ} {r p q R P f : ℝ → ℝ}

private lemma close_eq (ht : 0 < T) (hq : ContinuousOn q (Icc 0 T))
    (hf : ContinuousOn f (Icc 0 T)) (h : EqOn q f (Ioo 0 T)) : EqOn q f (Icc 0 T) := by
  have hc := (hq.sub hf).preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (x := (0:ℝ)))
  have hs : Ioo 0 T ⊆ Icc 0 T ∩ (fun t => q t - f t) ⁻¹' {0} :=
    fun _ hu => ⟨Ioo_subset_Icc_self hu,sub_eq_zero.mpr (h hu)⟩
  have he := closure_minimal hs hc
  rw [closure_Ioo ht.ne] at he
  exact fun _ hh => sub_eq_zero.mp (he hh).2

lemma Track.rigid (n : Track T F q r p) (b : Track T F f R P)
    (ht : T ∈ Icc 0 (π/2)) (hf : 0 < F) (hr : EqOn r R (Icc 0 T)) :
    EqOn p P (Icc 0 T) ∧ EqOn q f (Icc 0 T) := by
  obtain ⟨_,m⟩ := n.physical
  obtain ⟨_,k⟩ := b.physical
  rcases ht.1.eq_or_lt with hz|hz
  · have hs : ∀ t ∈ Icc 0 T, t = 0 := fun _ h => by linarith [h.1,h.2]
    exact ⟨fun _ h => by rw [hs _ h,m.p0,k.p0],fun _ h => by rw [hs _ h,n.cap.start,b.cap.start]⟩
  have hp : EqOn p P (Icc 0 T) := by
    refine close_eq hz m.cp k.cp ?_
    intro t h
    exact (m.dr t h).unique ((k.dr t h).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds h.1 h.2) (fun _ hu => hr hu)))
  refine ⟨hp,close_eq hz (n.cap.continuous hf.le) (b.cap.continuous hf.le) ?_⟩
  intro t h
  have he := (m.dp t h).unique ((k.dp t h).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds h.1 h.2) (fun _ hu => hp hu)))
  rw [hr (Ioo_subset_Icc_self h)] at he
  have hv := k.positive t (Ioo_subset_Icc_self h)
  field_simp at he
  nlinarith

theorem Track.crossing_eq (n : Track T F q r p) (b : Track T F f R P)
    (ht : T ∈ Icc 0 (π/2)) (hf : 0 < F) (hr : r T = R T)
    {s : ℝ} (hs : s ∈ Icc 0 T)
    (h₁ : ∀ t ∈ Icc 0 s, q t ≤ f t) (h₂ : ∀ t ∈ Icc s T, f t ≤ q t)
    (hp : p T ≤ P T) :
    EqOn p P (Icc 0 T) ∧ EqOn q f (Icc 0 T) := by
  have before := (b.restrict hs).order (n.restrict hs) (in_window ht hs) h₁
  have after := n.backwards b ht hs h₂ hr hp
  apply n.rigid b ht hf
  intro t h
  rcases le_total t s with hts|hst
  · exact (before.2 after.1 ⟨h.1,hts⟩).symm
  · exact after.2 before.1 ⟨hst,h.2⟩

theorem Track.crossing (n : Track T F q r p) (b : Track T F f R P)
    (ht : T ∈ Icc 0 (π/2)) (hf : 0 < F) (hr : r T = R T)
    {s : ℝ} (hs : s ∈ Icc 0 T)
    (h₁ : ∀ t ∈ Icc 0 s, q t ≤ f t) (h₂ : ∀ t ∈ Icc s T, f t ≤ q t) :
    P T ≤ p T := by
  rcases le_total (P T) (p T) with h|h
  · exact h
  exact ((n.crossing_eq b ht hf hr hs h₁ h₂ h).1 (right_mem_Icc.mpr ht.1)).ge

end Wind
