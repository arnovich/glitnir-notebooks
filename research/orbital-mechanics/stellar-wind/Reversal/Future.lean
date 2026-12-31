import LongWind.Unique
import Reversal.Model

/-!
# Continuing the motion forever

Freeze the loss at the end of the second burst. Consistent restrictions
of finite-time solutions define one trajectory on the positive half-line.
-/

noncomputable section
namespace Reversal
open Set Real OrbitLoss

variable {a T t : ℝ} {θ r p q : ℝ → ℝ}

/-- The two pulses followed by no further loss. -/
def stopped (a t : ℝ) := wind a (min t π)

lemma stopped_after (ha : a ∈ Icc (0:ℝ) (3/5)) (ht : π ≤ t) : stopped a t = 3/5 := by
  rw [stopped,min_eq_right ht,(schedule ha).2.1]

lemma stopped_cap (ha : a ∈ Icc (0:ℝ) (3/5)) (T : ℝ) : Capped T 1 id (stopped a) := by
  refine ⟨by rw [stopped,min_eq_left pi_pos.le,(schedule ha).1.start],?_⟩
  intro s t hs hst _
  have hh := (schedule ha).1.change (le_min hs pi_pos.le)
    (min_le_min hst (le_refl π)) (min_le_right _ _)
  refine ⟨hh.1,hh.2.trans ?_⟩
  simp only [one_mul,id_eq]
  rw [sub_le_iff_le_add,add_comm,← min_add_add_right]
  exact min_le_min (by linarith) (by linarith)

lemma stopped_law (ha : a ∈ Icc (0:ℝ) (3/5)) (ht : 0 ≤ T) : LongWind.Law T (stopped a) :=
  LongWind.of_cap zero_le_one (stopped_cap ha T)
    ((law ha).bounds ⟨le_min ht pi_pos.le,min_le_right _ _⟩).2

private lemma agree {φ f R P : ℝ → ℝ}
    (n : Newton T θ q r p) (ht : 0 ≤ T) (hθ : EqOn φ θ (Icc 0 T))
    (hq : EqOn f q (Icc 0 T)) (hr : EqOn R r (Icc 0 T)) (hp : EqOn P p (Icc 0 T)) :
    Newton T φ f R P := by
  have h₀ := left_mem_Icc.mpr ht
  refine ⟨⟨(hθ h₀).trans n.turn.start,n.turn.cont.congr hθ,?_,fun _ _ => sq_nonneg _⟩,
    n.cr.congr hr,n.cp.congr hp,fun t h => (hr h).symm ▸ n.positive t h,
    (hr h₀).trans n.r0,(hp h₀).trans n.p0,?_,?_⟩
  · intro s hs
    rw [hr (Ioo_subset_Icc_self hs)]
    exact (n.turn.speed s hs).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) (fun _ h => hθ h))
  · intro s hs
    rw [hp (Ioo_subset_Icc_self hs)]
    exact (n.dr s hs).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) (fun _ h => hr h))
  · intro s hs
    rw [hr (Ioo_subset_Icc_self hs),hq (Ioo_subset_Icc_self hs)]
    exact (n.dp s hs).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) (fun _ h => hp h))

lemma observed (n : Newton π θ (stopped a) r p) : Newton π θ (wind a) r p :=
  agree n pi_pos.le (fun _ _ => rfl)
    (fun _ ht => by rw [stopped,min_eq_left ht.2]) (fun _ _ => rfl) (fun _ _ => rfl)

/-- One triple solves the physical equations on every finite interval.
There are no restrictions on the length of the subsequent coast. -/
theorem forever (ha : a ∈ Icc (0:ℝ) (3/5)) :
    ∃ θ r p, ∀ T : ℝ, 0 ≤ T → Newton T θ (stopped a) r p := by
  have finite (T : ℝ) : ∃ θ r p, Newton (max 0 T) θ (stopped a) r p :=
    LongWind.exists_motion (le_max_left _ _) (stopped_law ha (le_max_left _ _))
  choose φ R P h using finite
  refine ⟨fun t => φ t t,fun t => R t t,fun t => P t t,?_⟩
  intro T ht
  have n : Newton T (φ T) (stopped a) (R T) (P T) :=
    (h T).restrict (le_max_right _ _)
  have he (t : ℝ) (hs : t ∈ Icc 0 T) :=
    LongWind.unique hs.1 (stopped_law ha hs.1)
      ((h t).restrict (le_max_right _ _)) (n.restrict hs.2)
  exact agree n ht (fun t hs => (he t hs).1 (right_mem_Icc.mpr hs.1)) (fun _ _ => rfl)
    (fun t hs => (he t hs).2.1 (right_mem_Icc.mpr hs.1))
    (fun t hs => (he t hs).2.2 (right_mem_Icc.mpr hs.1))

end Reversal
