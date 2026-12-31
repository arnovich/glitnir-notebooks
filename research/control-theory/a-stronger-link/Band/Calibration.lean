import Coupling.Location

/-! # The ideal endpoint and the two proportional drives

At the simple ceiling the source, both lossy amplitudes and the
oriented output are fixed. The same calculation gives the two
multipliers M and N of the proportional controls. -/
namespace Chain.Band
noncomputable section

structure Scale (g K P S : ℝ) where
  M : ℝ
  N : ℝ
  A : ℝ
  hg : 0 < g
  hk : 0 < K
  hp : 0 < P
  hs : 0 < S
  hm : 0 < M
  hn : 0 < N
  ha : 0 < A
  pump : M = P+2*g
  stokes : N*A = S
  aim : A^2 = envelope g K P S
  matchOutput : M*(S+2*g)*A^2 = P*S

variable {g K P S : ℝ}

theorem scale (hg : 0 < g) (hp : 0 < P) (hs : 0 < S)
    (over : (P+2*g)*(S+2*g) < 4*K^2) (hk : 0 ≤ K) :
    Nonempty (Scale g K P S) := by
  have pos : 0 < envelope g K P S := by rw [envelope,ite_eq_right (not_le.mpr over)]; positivity
  let A := Real.sqrt (envelope g K P S)
  have hA : 0 < A := Real.sqrt_pos.mpr pos
  have eq : A^2 = envelope g K P S := Real.sq_sqrt pos.le
  have h : 0 < K := lt_of_le_of_ne hk (by
    rintro rfl
    linarith only [over,show 0 < (P+2*g)*(S+2*g) by positivity])
  refine ⟨⟨P+2*g,S/A,A,hg,h,hp,hs,by positivity,by positivity,hA,rfl,div_mul_cancel₀ _ hA.ne',
    eq,?_⟩⟩
  rw [eq,envelope,ite_eq_right (not_le.mpr over),mul_div_cancel₀ _ (by positivity)]

namespace Scale
variable (q : Scale g K P S)

def left : ℝ := 2*g/q.M

def energy (x a b y : ℝ) : ℝ :=
  (x-q.left)^2+a^2+b^2+y^2+(4*g/q.N)*y

def full : ℝ := q.A^2+(4*g/q.N)*q.A

theorem endpoint : q.M*(1-q.left) = P := by
  rw [left,mul_sub,mul_one,mul_div_cancel₀ _ q.hm.ne',q.pump]
  ring

theorem output : q.N*P = q.M*(S+2*g)*q.A := by
  apply mul_right_cancel₀ q.ha.ne'
  linear_combination P*q.stokes - q.matchOutput

theorem available :
    q.energy 1 0 0 0 + (2*g/q.M^2)*P + (2*g/q.N^2)*S = q.full := by
  have hm := q.hm
  have hn := q.hn
  have ha := q.ha
  have h : 1-q.left = P/q.M := (eq_div_iff hm.ne').mpr ((mul_comm _ _).trans q.endpoint)
  have u : (P/q.M)^2+(2*g/q.M^2)*P = P/q.M := by
    field_simp
    linear_combination -P*q.pump
  have v : P/q.M = q.A^2+(2*g/q.N)*q.A := by
    field_simp
    linear_combination q.output - q.M*q.A*q.stokes
  have w : (2*g/q.N^2)*S = (2*g/q.N)*q.A := by
    field_simp
    linear_combination -g*q.stokes
  unfold energy full
  rw [h]
  linear_combination u+v+w

theorem forced {x a b y : ℝ} (hy : q.A ≤ y) (h : q.energy x a b y ≤ q.full) :
    x = q.left ∧ a = 0 ∧ b = 0 ∧ y = q.A := by
  have h₁ := pow_le_pow_left₀ q.ha.le hy 2
  have h₂ := div_pos (mul_pos (by norm_num : (0:ℝ) < 4) q.hg) q.hn
  unfold energy full at h
  have he : y = q.A := by
    refine le_antisymm ?_ hy
    apply le_of_mul_le_mul_left _ h₂
    linarith only [h,h₁,sq_nonneg (x-q.left),sq_nonneg a,sq_nonneg b]
  rw [he] at h
  refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ?_),sq_eq_zero_iff.mp ?_,sq_eq_zero_iff.mp ?_,he⟩ <;>
    linarith only [h,sq_nonneg (x-q.left),sq_nonneg a,sq_nonneg b]

end Scale
end
end Chain.Band
