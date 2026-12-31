import PeriodicFlow.InitialSpectrum

/-! Each finite time jet records a continuous, rapidly decreasing series for
each successive time derivative on the same closed interval. -/

namespace PeriodicFlow
open Set

def TimeJet (T : ℝ) : ℕ → (ℝ → Spectrum) → Prop
  | 0, a => SmoothPath frequency T a
  | n+1, a => SmoothPath frequency T a ∧ ∃ b : ℝ → Spectrum,
      (∀ k, ∀ s ∈ Ioo (0 : ℝ) T, HasDerivAt (fun z => a z k) (b s k) s) ∧ TimeJet T n b

variable {T : ℝ} {a b : ℝ → Spectrum} {n : ℕ}

theorem TimeJet.base (ha : TimeJet T n a) : SmoothPath frequency T a := by
  cases n with
  | zero => exact ha
  | succ n => exact ha.1

theorem TimeJet.pred (ha : TimeJet T (n+1) a) : TimeJet T n a := by
  induction n generalizing a with
  | zero => exact ha.base
  | succ n ih =>
    obtain ⟨h, b, d, jet⟩ := ha
    exact ⟨h, b, d, ih jet⟩

theorem SmoothPath.add (ha : SmoothPath frequency T a) (hb : SmoothPath frequency T b) :
    SmoothPath frequency T (fun t => a t + b t) := by
  intro j
  simp only [Pi.add_apply, smul_add]
  exact (ha j).add (hb j)

theorem TimeJet.add (ha : TimeJet T n a) (hb : TimeJet T n b) :
    TimeJet T n (fun t => a t + b t) := by
  induction n generalizing a b with
  | zero => exact ha.base.add hb.base
  | succ n ih =>
    obtain ⟨ca, u, du, hu⟩ := ha
    obtain ⟨cb, v, dv, hv⟩ := hb
    exact ⟨ca.add cb, (fun t => u t + v t),
      fun k s hs => (du k s hs).add (dv k s hs), ih hu hv⟩

theorem SmoothPath.sub (ha : SmoothPath frequency T a) (hb : SmoothPath frequency T b) :
    SmoothPath frequency T (fun t => a t - b t) := by
  intro j
  simp only [Pi.sub_apply, smul_sub]
  exact (ha j).sub (hb j)

theorem TimeJet.sub (ha : TimeJet T n a) (hb : TimeJet T n b) :
    TimeJet T n (fun t => a t - b t) := by
  induction n generalizing a b with
  | zero => exact ha.base.sub hb.base
  | succ n ih =>
    obtain ⟨ca, u, du, hu⟩ := ha
    obtain ⟨cb, v, dv, hv⟩ := hb
    exact ⟨ca.sub cb, (fun t => u t - v t),
      fun k s hs => (du k s hs).sub (dv k s hs), ih hu hv⟩

end PeriodicFlow
