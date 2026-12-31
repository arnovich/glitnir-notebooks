import SAIF.Ball
import SAIF.Tube

/-! # Two coordinate frames for the error

The original order is precursor, free output, controller difference, second
pool and occupied sites. Each frame keeps the controller difference first
and isolates the fast pool correction in the fourth row. All entries are
exact multiples of 10⁻⁸. The final row in the unloaded phase retains the
occupied-sites coordinate, so both inverses work on the whole space.
-/

namespace SAIF.Tube

private def v (n : ℕ) : Ball := ⟨Nat.mul n 10000000000, 0, 0⟩

def frame (loaded : Bool) : Mat Ball :=
  if loaded then
    ![![v 0, v 0, v 100000000, v 0, v 0],
      ![v 0, v 100000000, -v 28000000, v 0, v 100000000],
      ![v 100000000, v 23432000, -v 22300000, -v 36000000, v 12100000],
      ![v 0, -v 3700000, v 2000000, v 100000000, v 0],
      ![v 0, -v 21000000, -v 200000, v 0, v 79000000]]
  else
    ![![v 0, v 0, v 100000000, v 0, v 0],
      ![v 0, v 100000000, -v 43000000, v 0, v 100000000],
      ![v 100000000, v 21920000, -v 33240000, -v 40000000, v 20000000],
      ![v 0, -v 4800000, v 3600000, v 100000000, v 0],
      ![v 0, v 0, v 0, v 0, v 100000000]]

def back (loaded : Bool) : Mat Ball :=
  if loaded then
    ![![v 16000000, -v 20000000, v 100000000, v 36000000, v 10000000],
      ![v 21920000, v 79000000, v 0, v 0, -v 100000000],
      ![v 100000000, v 0, v 0, v 0, v 0],
      ![-v 1188960, v 2923000, v 0, v 100000000, -v 3700000],
      ![v 6080000, v 21000000, v 0, v 0, v 100000000]]
  else
    ![![v 23200000, -v 20000000, v 100000000, v 40000000, v 0],
      ![v 43000000, v 100000000, v 0, v 0, -v 100000000],
      ![v 100000000, v 0, v 0, v 0, v 0],
      ![-v 1536000, v 4800000, v 0, v 100000000, -v 4800000],
      ![v 0, v 0, v 0, v 0, v 100000000]]

noncomputable def realFrame (loaded : Bool) : Mat ℝ :=
  fun i j => (frame loaded i j).mid

noncomputable def realBack (loaded : Bool) : Mat ℝ :=
  fun i j => (back loaded i j).mid

private theorem mid_v (n : ℕ) : (v n).mid = (n : ℝ) / 100000000 := by
  change (((n * 10000000000 : ℕ) : ℝ) - (0 : ℕ)) / scale = _
  norm_num [scale]
  ring

private theorem mid_neg (a : Ball) : (-a).mid = -a.mid := by
  change ((a.n : ℝ) - a.p) / scale = -(((a.p : ℝ) - a.n) / scale)
  ring

theorem unmix (loaded : Bool) (x : State) :
    mix (realBack loaded) (mix (realFrame loaded) x) = x := by
  funext i
  cases loaded <;> fin_cases i <;>
    norm_num [mix, dot, realFrame, realBack, back, frame, mid_v, mid_neg] <;> ring

end SAIF.Tube
