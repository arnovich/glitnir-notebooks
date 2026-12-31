import FullOrbit.Pair
import FullOrbit.Signs

/-!
# Comparing physical wind rates at equal angles

The test has a zero for each sign change. Repeated terminal zeros remove
unobserved coordinates from the endpoint identity.
-/

noncomputable section
namespace FullOrbit
open Set Real MeasureTheory OrbitLoss

variable {L F x y z s ε : ℝ} {X Y : Arc L}

/-- The first coordinate is always observed. Each additional sign
change needs one more terminal observation. -/
structure Readings (X Y : Arc L) (x y z : ℝ) : Prop where
  t : X.t L = Y.t L
  radius : x = L ∨ X.x L = Y.x L
  velocity : y = L ∨ X.p L = Y.p L
  loss : z = L ∨ X.q L = Y.q L

def Fits (x y z t v : ℝ) : Prop :=
  (t < x → 0 ≤ v) ∧ (x < t → t < y → v ≤ 0) ∧
  (y < t → t < z → 0 ≤ v) ∧ (z < t → v ≤ 0)

def Agrees (X Y : Arc L) : Prop :=
  ∀ᵐ s ∂volume, s ∈ Ioo 0 L → rate X s = rate Y s

variable (K : Test (field X Y))

lemma Pattern.zero_score (p : Pattern K x y z) (d : Knots L x y z)
    (h : Readings X Y x y z) : K.score L = 0 := by
  have a : K.k L * (X.q L-Y.q L) = 0 := by
    rcases h.loss with e|e
    · rw [p.end₁ e,zero_mul]
    rw [e,sub_self,mul_zero]
  have b : K.v L * (X.p L-Y.p L) = 0 := by
    rcases h.velocity with e|e
    · rw [p.end₂ e,zero_mul]
    rw [e,sub_self,mul_zero]
  have c : (K.raw L - K.k L) * (Y.x L-X.x L) = 0 := by
    rcases h.radius with e|e
    · have ez := le_antisymm d.finish (e.ge.trans (d.left.trans d.right))
      simp [Test.raw,p.end₁ ez,p.end₃ e]
    rw [e,sub_self,mul_zero]
  simp [Test.score,a,b,c,h.t]

lemma Pattern.product (p : Pattern K x y z) (hs : s ∈ Ioo 0 L)
    (a : s ≠ x) (b : s ≠ y) (c : s ≠ z)
    (fit : Fits x y z s (ε * (rate X s - rate Y s))) :
    K.k s ≠ 0 ∧ 0 ≤ ε * (K.k s * gap X Y s) := by
  suffices hh : K.k s ≠ 0 ∧ 0 ≤ K.k s * (ε * (rate X s - rate Y s)) by
    refine ⟨hh.1,?_⟩
    rw [gap,← mul_div_assoc,← mul_div_assoc]
    apply div_nonneg _ (sum_pos X Y s (Ioo_subset_Icc_self hs)).le
    linarith only [hh.2]
  rcases a.lt_or_gt with h|h
  · have u := p.first s ⟨hs.1,h⟩
    exact ⟨u.ne',mul_nonneg u.le (fit.1 h)⟩
  rcases b.lt_or_gt with i|i
  · have u := p.second s ⟨h,i⟩
    exact ⟨u.ne,mul_nonneg_of_nonpos_of_nonpos u.le (fit.2.1 h i)⟩
  rcases c.lt_or_gt with j|j
  · have u := p.third s ⟨i,j⟩
    exact ⟨u.ne',mul_nonneg u.le (fit.2.2.1 i j)⟩
  have u := p.fourth s ⟨j,hs.2⟩
  exact ⟨u.ne,mul_nonneg_of_nonpos_of_nonpos u.le (fit.2.2.2 j)⟩

theorem match_rates (hf : 0 < F) (hx : Capped L F X.t X.q) (hy : Capped L F Y.t Y.q)
    (h : Separated (field X Y)) (d : Knots L x y z) (e : Readings X Y x y z)
    (he : ε ≠ 0)
    (f : ∀ᵐ s ∂volume, s ∈ Ioo 0 L → Fits x y z s (ε * (rate X s - rate Y s))) :
    Agrees X Y := by
  obtain ⟨U,p⟩ := h.signs d
  have ac := U.score_ac hf hx hy
  let g := fun t => ε * deriv U.score t
  have key : ∀ᵐ s ∂volume, s ∈ Ioc 0 L →
      0 ≤ g s ∧ (g s = 0 → rate X s = rate Y s) := by
    filter_upwards [f,U.deriv_ae hf hx hy,volume.ae_ne x,volume.ae_ne y,volume.ae_ne z,
      volume.ae_ne L] with s fs ds a b c ne hs
    have hi : s ∈ Ioo 0 L := ⟨hs.1,lt_of_le_of_ne hs.2 ne⟩
    obtain ⟨u,v⟩ := p.product U hi a b c (fs hi)
    unfold g
    rw [ds hi]
    refine ⟨v,fun hz => ?_⟩
    have h₀ := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left he)).resolve_left u
    have h₁ := (div_eq_zero_iff.mp h₀).resolve_right (sum_pos X Y s (Ioo_subset_Icc_self hi)).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left two_ne_zero)
  have nn : 0 ≤ᵐ[volume.restrict (Ioc 0 L)] g :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (key.mono fun _ k hs => (k hs).1)
  have zero : ∫ s in (0:ℝ)..L, g s = 0 := by
    unfold g
    rw [intervalIntegral.integral_const_mul,
      ac.integral_deriv_eq_sub,p.zero_score U d e,U.initial,sub_zero,mul_zero]
  have eg := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae X.ht nn
    (ac.intervalIntegrable_deriv.const_mul ε)).mp zero
  filter_upwards [key,(ae_restrict_iff' measurableSet_Ioc).mp eg] with s hs es hi
  exact (hs (Ioo_subset_Ioc_self hi)).2 (es (Ioo_subset_Ioc_self hi))

end FullOrbit
