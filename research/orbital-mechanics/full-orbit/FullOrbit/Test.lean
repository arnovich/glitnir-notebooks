import FullOrbit.Path

/-!
# Four angular test functions

The third coordinate j absorbs the possibly nonsmooth cumulative mass.
The equations for the tests use continuous coefficients only.
-/

noncomputable section
namespace FullOrbit
open Set Real

structure Field (L : ℝ) where
  c : ℝ → ℝ
  d : ℝ → ℝ
  e : ℝ → ℝ
  f : ℝ → ℝ
  cc : ContinuousOn c (Icc 0 L)
  cd : ContinuousOn d (Icc 0 L)
  ce : ContinuousOn e (Icc 0 L)
  cf : ContinuousOn f (Icc 0 L)
  pos : ∀ s ∈ Icc 0 L, 0 < d s

variable {L : ℝ}

structure Test (A : Field L) where
  k : ℝ → ℝ
  v : ℝ → ℝ
  j : ℝ → ℝ
  b : ℝ
  ck : ContinuousOn k (Icc 0 L)
  cv : ContinuousOn v (Icc 0 L)
  cj : ContinuousOn j (Icc 0 L)
  dk : ∀ s ∈ Ioo 0 L, HasDerivAt k (v s) s
  dv : ∀ s ∈ Ioo 0 L, HasDerivAt v (j s - A.c s * k s) s
  dj : ∀ s ∈ Ioo 0 L, HasDerivAt j (A.d s * b + A.e s * k s + A.f s * v s) s

variable {A : Field L}

/-- An elementary column operation on solutions. -/
def Test.remove (K : Test A) (a : ℝ) (U : Test A) : Test A where
  k s := K.k s - a * U.k s
  v s := K.v s - a * U.v s
  j s := K.j s - a * U.j s
  b := K.b - a * U.b
  ck := K.ck.sub (U.ck.const_mul _)
  cv := K.cv.sub (U.cv.const_mul _)
  cj := K.cj.sub (U.cj.const_mul _)
  dk s h := (K.dk s h).sub ((U.dk s h).const_mul a)
  dv s h := by
    convert (K.dv s h).sub ((U.dv s h).const_mul a) using 1
    ring
  dj s h := by
    convert (K.dj s h).sub ((U.dj s h).const_mul a) using 1
    ring

variable (X Y : Arc L)

def m (s : ℝ) := (X.q s + Y.q s)/2
def D (s : ℝ) := (X.x s + Y.x s) / ((X.x s)^2 * (Y.x s)^2)
def R (s : ℝ) := 2 * (X.x s + Y.x s) / ((X.x s)^2 + (Y.x s)^2)
def R' (s : ℝ) := (2 * (-X.p s + -Y.p s) * ((X.x s)^2 + (Y.x s)^2) -
  2 * (X.x s + Y.x s) * (2 * X.x s * -X.p s + 2 * Y.x s * -Y.p s)) /
    ((X.x s)^2 + (Y.x s)^2)^2

lemma sum_pos (s : ℝ) (h : s ∈ Icc 0 L) : 0 < (X.x s)^2 + (Y.x s)^2 := by
  have := X.pos s h
  positivity

lemma cm : ContinuousOn (m X Y) (Icc 0 L) := (X.cq.add Y.cq).div_const _

lemma cR : ContinuousOn (R X Y) (Icc 0 L) :=
  ((X.cx.add Y.cx).const_mul 2).div ((X.cx.pow 2).add (Y.cx.pow 2))
    (fun s h => (sum_pos X Y s h).ne')

lemma cD : ContinuousOn (D X Y) (Icc 0 L) :=
  (X.cx.add Y.cx).div ((X.cx.pow 2).mul (Y.cx.pow 2))
    (fun s h => mul_ne_zero (pow_ne_zero _ (X.pos s h).ne') (pow_ne_zero _ (Y.pos s h).ne'))

lemma cR' : ContinuousOn (R' X Y) (Icc 0 L) := by
  have a := X.cx
  have b := Y.cx
  have c := X.cp
  have d := Y.cp
  have denom := (a.pow 2).add (b.pow 2)
  have both := ((a.const_mul 2).mul c.neg).add ((b.const_mul 2).mul d.neg)
  exact ((((c.neg.add d.neg).const_mul 2).mul denom).sub
    (((a.add b).const_mul 2).mul both)).div (denom.pow 2)
      (fun s h => pow_ne_zero _ (sum_pos X Y s h).ne')

lemma dR (s : ℝ) (hs : s ∈ Ioo 0 L) : HasDerivAt (R X Y) (R' X Y s) s := by
  have a := X.dx s hs
  have b := Y.dx s hs
  convert ((a.add b).const_mul 2).div ((a.pow 2).add (b.pow 2))
    (sum_pos X Y s (Ioo_subset_Icc_self hs)).ne' using 1
  · rfl
  norm_num [R',Pi.pow_apply,Pi.add_apply]

def field : Field L where
  c s := 1 + m X Y s * R X Y s
  d := D X Y
  e s := m X Y s * R' X Y s
  f s := m X Y s * R X Y s
  cc := continuousOn_const.add ((cm X Y).mul (cR X Y))
  cd := cD X Y
  ce := (cm X Y).mul (cR' X Y)
  cf := (cm X Y).mul (cR X Y)
  pos s h := by
    have := X.pos s h
    have := Y.pos s h
    unfold D
    positivity

end FullOrbit
