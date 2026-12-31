import Fast.Ledger

/-! # The stopping rule

The intended common occupation is F. Stop as soon as the larger of
the two occupations equals (1−η)F. If both were to remain smaller,
the intermediate population would be bounded below by a positive
constant, in conflict with the finite total loss. -/
namespace Chain.Fast
noncomputable section

structure Target (g P Z : ℝ) where
  M : ℝ
  N : ℝ
  F : ℝ
  mpos : 0 < M
  npos : 0 < N
  fpos : 0 < F
  hg : 0 < g
  hp : 0 < P
  hpz : P ≤ Z
  costP : M^2*F = P
  costZ : N^2*F = Z
  tune : M = rate g P Z
  output : (N*F)^2 = P*Z/M^2

variable {g P K Z a b occ δ η : ℝ}

theorem target (hg : 0 < g) (hp : 0 < P) (hpz : P ≤ Z) : Nonempty (Target g P Z) := by
  let M := rate g P Z
  let F := P/M^2
  let N := Real.sqrt (Z/F)
  have hz := hp.trans_le hpz
  have hm : 0 < M := by unfold M rate; positivity
  have hf : 0 < F := by unfold F; positivity
  have hn : 0 < N := by unfold N; positivity
  have nz : N^2*F = Z := by
    unfold N
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hf.ne']
  refine ⟨⟨M,N,F,hm,hn,hf,hg,hp,hpz,?_,nz,rfl,?_⟩⟩
  · exact mul_div_cancel₀ _ (by positivity)
  · rw [mul_pow,sq F,← mul_assoc,nz]
    unfold F
    ring

namespace Target

variable (q : Target g P Z)

def cutoff : ℝ := (2*g+Z)*scale g q.M q.N/P

def error : ℝ := q.N*(q.cutoff*q.F+1+q.F*(2*scale g q.M q.N))

include q in
theorem hz : 0 < Z := q.hp.trans_le q.hpz

theorem scale_pos : 0 < scale g q.M q.N := by
  have hg := q.hg
  unfold scale
  positivity

theorem cutoff_pos : 0 < q.cutoff := by
  have hs := q.scale_pos
  have hp := q.hp
  have hg := q.hg
  have hz := q.hz
  unfold cutoff
  positivity

theorem error_pos : 0 < q.error := by
  have hs := q.scale_pos
  have hn := q.npos
  have hf := q.fpos
  have hc := q.cutoff_pos
  unfold error
  positivity

theorem amp_le : q.N*q.F ≤ 1 := by
  have hm := q.mpos
  have hz := q.hz
  have hp := q.hp
  have hg := q.hg
  have H : (q.N*q.F)^2 ≤ 1 := by
    rw [q.output,div_le_one (by positivity),q.tune,rate]
    nlinarith only [sq_nonneg (P-Z),mul_pos hp hg,mul_pos hz hg,sq_nonneg g]
  nlinarith only [H]

theorem active (hk : 0 < K) (hη : 0 ≤ η) (h : K*η = q.cutoff)
    (u : Ledger g K q.M q.N δ a b occ) (budget : max a b ≤ (1-η)*q.F) :
    K*δ^2 ≤ (K+(2*g+Z)/2)*occ := by
  obtain ⟨ha,hb⟩ := max_le_iff.mp budget
  have hg := q.hg
  have hz := q.hz
  have a₀ := u.left
  have b₀ := u.right
  have pa : (q.M*a)^2 ≤ (1-η)*P*a := by
    linear_combination q.M^2*a * ha + (1-η)*a*q.costP
  have pb : (q.N*b)^2 ≤ (1-η)*Z*b := by
    linear_combination q.N^2*b * hb + (1-η)*b*q.costZ
  have hc : δ^2+(2*g+Z)*(a-b)+η*P*(a+b) ≤ occ := by
    have H := q.tune
    unfold rate at H
    linear_combination pa + pb - u.total - 2*a*H + η*b*q.hpz
  have cost : K*η*P = (2*g+Z)*scale g q.M q.N := by
    rw [h,cutoff,div_mul_cancel₀ _ q.hp.ne']
  linear_combination K*hc + (2*g+Z)*(abs_le.mp u.balance).1 - (a+b)*cost

theorem accurate (hk : 0 < K) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hη : 0 ≤ η) (h : K*η = q.cutoff) (u : Ledger g K q.M q.N δ a b occ)
    (hit : max a b = (1-η)*q.F) :
    0 ≤ q.N*q.F-q.N*b ∧ q.N*q.F-q.N*b ≤ q.error/K := by
  have hn := q.npos
  have hg := q.hg
  have hf := q.fpos
  have hc := q.scale_pos
  have hsum := add_nonneg u.left u.right
  have ho : occ ≤ 2 := by
    linarith only [u.total,pow_le_pow_left₀ hd.le hd' 2,mul_nonneg hg.le hsum,
      sq_nonneg (1-q.M*a),sq_nonneg (q.N*b)]
  have ea := (le_max_left a b).trans_eq hit
  have eb := (le_max_right a b).trans_eq hit
  have ha : a ≤ q.F := by linarith only [ea,mul_nonneg hη hf.le]
  have hb : b ≤ q.F := by linarith only [eb,mul_nonneg hη hf.le]
  have bind : K*(a-b) ≤ 1+q.F*(2*scale g q.M q.N) := by
    linear_combination (abs_le.mp u.balance).2+(1/2)*ho+scale g q.M q.N*ha+scale g q.M q.N*hb
  have gap : K*(max a b-b) ≤ 1+q.F*(2*scale g q.M q.N) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h,sub_self,mul_zero]
      positivity
    · rw [max_eq_left h]
      exact bind
  rw [hit] at gap
  refine ⟨sub_nonneg.mpr (mul_le_mul_of_nonneg_left hb hn.le),?_⟩
  rw [le_div_iff₀ hk,error]
  linear_combination q.N*gap + q.N*q.F*h

end Target
end
end Chain.Fast
