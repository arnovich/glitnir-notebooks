import FullOrbit.GlobalCompact
import FullOrbit.GlobalMix
import FullOrbit.GlobalOpen

/-! Continuation before the final parameter uses openness only at
interior schedules. Compactness supplies the endpoint, even if it is
a boundary pulse or lies at the full physical period. -/

noncomputable section
namespace FullOrbit.Global
open Set Real Wind OrbitLoss Chart

variable {T F Q v : ℝ} {a q θ r p : ℝ → ℝ} {z : S}

theorem propagate {G : ℝ → Observation}
    (ht : 0 ≤ T) (hf : 0 < F) (hq : Q < 1)
    (c : ContinuousOn G (Icc 0 1)) (h : G 0 ∈ outputs F)
    (step : ∀ v ∈ Ico (0:ℝ) 1, G v ∈ outputs F →
      G v ∈ bounded T F Q ∧ G v ∈ interior (outputs F)) :
    G 1 ∈ outputs F := by
  have closed := (bounded_compact ht hf hq).isClosed
  have connected := isPreconnected_Ico.image G (c.mono Ico_subset_Icc_self)
  have cover : G '' Ico (0:ℝ) 1 ⊆ interior (outputs F) ∪ (bounded T F Q)ᶜ := by
    rintro _ ⟨v,hv,rfl⟩
    by_cases hw : G v ∈ bounded T F Q
    · exact Or.inl (step v hv hw.1).2
    exact Or.inr hw
  have start : (G '' Ico (0:ℝ) 1 ∩ interior (outputs F)).Nonempty :=
    ⟨_,mem_image_of_mem G (left_mem_Ico.mpr zero_lt_one),
      (step _ (left_mem_Ico.mpr zero_lt_one) h).2⟩
  have all : MapsTo G (Ico 0 1) (bounded T F Q) := by
    intro v hv
    by_contra hn
    obtain ⟨_,⟨u,hu,rfl⟩,hi,hb⟩ := connected _ _ isOpen_interior closed.isOpen_compl cover
      start ⟨_,mem_image_of_mem G hv,hn⟩
    exact hb (step u hu (interior_subset hi)).1
  have hc : 1 ∈ closure (Ico (0:ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact right_mem_Icc.mpr zero_le_one
  have he := ((c 1 (right_mem_Icc.mpr zero_le_one)).mono Ico_subset_Icc_self).mem_closure hc all
  rw [closed.closure_eq] at he
  exact he.1

/-- An interpolation parameter below one retains some of the seed.
If the current endpoint has only a boundary representative, the boundary
rule and extremality identify the entire wind with that seed. -/
theorem mix_interior (hf : 0 < F) (pr : PrefixRule F) (br : BoundaryRule F)
    (ht : T < 2*π) (hz : Interior T F z) (d : Capped T F id q)
    (hv : v ∈ Ico 0 1) (hq : Q ∈ Ico 0 1)
    (e : mix (pulse F (mass F z) (choice F z)) q v T = Q)
    (n : Newton T θ (mix (pulse F (mass F z) (choice F z)) q v) r p)
    (h : shot T Q θ r p ∈ outputs F) :
    shot T Q θ r p ∈ interior (outputs F) := by
  obtain ⟨w,hw,φ,R,P,m,hr,hp,ha⟩ := shot_mem.mp h
  by_cases rep : ∃ u : S, Interior T F u ∧ mass F u = Q ∧ choice F u = w
  · obtain ⟨u,hu,rfl,rfl⟩ := rep
    simpa only [shot,hr,hp,ha] using shot_interior hf pr ht hu m
  have dy := mix_cap (hz.cap hf) d (Ico_subset_Icc_self hv)
  have same := br ⟨hz.time.le,ht⟩ hq hw rep dy e n m hr hp ha
  have eq := mix_pulse hf (hz.cap hf) d hv hw same
  have em := (e.symm.trans (eq (right_mem_Icc.mpr hz.time.le))).trans (hz.total hf)
  rw [em]
  exact shot_interior hf pr ht hz (congr_newton n eq)

/-- Put the four cuts at successive multiples of Q/(10 F). The last
one precedes T/2 even at the largest feasible loss. -/
theorem seed (hf : 0 < F) (hq : Q ∈ Ioo 0 1) (hc : Q ≤ F*T) :
    ∃ z : S, Interior (T/2) F z ∧ mass F z ≤ Q := by
  let a := Q / (10*F)
  have ha : 0 < a := div_pos hq.1 (by positivity)
  have hb : a ≤ T/10 := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    linarith
  let z : S := (a,2*a,3*a,4*a)
  have he : mass F z = Q/5 := by
    unfold mass z a
    dsimp
    field_simp
    ring
  exact ⟨z,⟨ha,show a < 2*a by linarith,show 2*a < 3*a by linarith,show 3*a < 4*a by linarith,
    show 4*a < T/2 by linarith,by linarith [hq.2]⟩,by linarith [hq.1]⟩

def instant (T v : ℝ) := T/2 + v*(T/2)

lemma instant_mem (ht : 0 ≤ T) (hv : v ∈ Icc 0 1) : instant T v ∈ Icc (T/2) T := by
  unfold instant
  exact ⟨le_add_of_nonneg_right (mul_nonneg hv.1 (by positivity)),
    by linarith [mul_le_mul_of_nonneg_right hv.2 ht]⟩

lemma mix_spread (hf : 0 < F) (da : Capped T F id a) (dq : Capped T F id q)
    (ha : a T ≤ 1) (he : q T ≤ 1) (v w s : ℝ) (hs : s ∈ Icc 0 T) :
    |mix a q v s - mix a q w s| ≤ |v-w| := by
  have h₁ := (LongWind.of_cap hf.le da ha).bounds hs
  have h₂ := (LongWind.of_cap hf.le dq he).bounds hs
  rw [show mix a q v s - mix a q w s = (v-w)*(q s-a s) by unfold mix; ring,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [h₁.2,h₂.1],by linarith [h₁.1,h₂.2]⟩)

end FullOrbit.Global
