import PeriodicFlow.Duhamel
import PeriodicFlow.PicardEnvelope

/-! A mild velocity solution on an interval determined only by the initial
Fourier mass. Its envelope is uniform in time and absolutely summable. -/

namespace PeriodicFlow
open Set

variable {G E : Type*} [AddCommGroup G] [DecidableEq G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {n : G → E} {r : G → ℝ} {T : ℝ}

/-- The Duhamel step maps the entire path space to itself. -/
private theorem picard_step (u₀ : G → E) (hn : ∀ k ≠ 0, ‖n k‖ = 1) (hr : ∀ k, 0 ≤ r k)
    (hu : Summable fun k => ‖u₀ k‖) (a : PicardPath G E T) :
    ∃ b : PicardPath G E T,
      (∀ k, ∀ s ∈ Icc (0 : ℝ) T,
        pathValue b s k = damped (r k) (u₀ k) (fun t => flux n (pathValue a t) k) s) ∧
      ‖b‖ ≤ mass u₀ + Real.sqrt T * (‖a‖ * ‖a‖ / 2) := by
  let step := fun s k => damped (r k) (u₀ k) (fun t => flux n (pathValue a t) k) s
  have hc := (path_regular a).accel n hn
  obtain ⟨f, hf0, hf, bound⟩ := bilinear_envelope a a hn
  let g := fun k => ‖u₀ k‖ + Real.sqrt T * f k
  have hg0 (k : G) : 0 ≤ g k := add_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hf0 k))
  have hg : HasSum g (mass u₀ + Real.sqrt T * (‖a‖ * ‖a‖ / 2)) :=
    hu.hasSum.add (hf.mul_left _)
  have step_le (k : G) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : ‖step s k‖ ≤ g k := by
    refine damped_norm _ (hr k) hs (hc.cont k) ?_
    intro t ht
    rw [flux_norm]
    exact bound k t ht
  have hstep : Regular T step :=
    ⟨fun k => damped_continuous _ _ (hc.cont k),
      g, hg0, hg.summable, fun s hs k => step_le k s hs⟩
  obtain ⟨b, hb⟩ := pack_path step hstep
  refine ⟨b, hb, path_norm_bound b hg0 hg ?_⟩
  intro k s hs
  rw [hb k s hs]
  exact step_le k s hs

/-- Local existence on the full frequency lattice via the heat kernel and
Banach contraction in the sum of continuous-path sup norms. -/
theorem local_fixed_point (n : G → E) (r : G → ℝ) (u₀ : G → E) (T : ℝ)
    (hn : ∀ k ≠ 0, ‖n k‖ = 1) (hr : ∀ k, 0 ≤ r k) (_ht : 0 ≤ T)
    (hu : Summable fun k => ‖u₀ k‖) (hsmall : Real.sqrt T * (mass u₀ + 1) ≤ 1 / 8) :
    ∃ a : ℝ → G → E, Regular T a ∧ ∀ k, ∀ s ∈ Icc (0 : ℝ) T,
      a s k = damped (r k) (u₀ k) (fun t => flux n (a t) k) s := by
  choose F heq hsize using (picard_step (T := T) u₀ hn hr hu)
  have diff (a b : PicardPath G E T) :
      ‖F a - F b‖ ≤ Real.sqrt T * ((‖a‖ + ‖b‖) / 2 * ‖a - b‖) := by
    obtain ⟨f, hf0, hf, bound⟩ := flux_envelope_diff a b hn
    refine path_norm_bound _ (fun k => mul_nonneg (Real.sqrt_nonneg T) (hf0 k))
      (hf.mul_left _) ?_
    intro k s hs
    rw [path_sub, Pi.sub_apply, heq a k s hs, heq b k s hs]
    exact damped_diff _ (hr k) hs (((path_regular a).accel n hn).cont k)
      (((path_regular b).accel n hn).cont k) (bound k)
  obtain ⟨a, ha⟩ := path_fixed_point F (mass u₀) (mass_nonneg _) hsmall hsize diff
  refine ⟨pathValue a, path_regular a, ?_⟩
  intro k s hs
  simpa only [ha] using heq a k s hs

end PeriodicFlow
