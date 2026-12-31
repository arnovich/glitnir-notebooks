import SAIF.Parabolic
import SAIF.SmallLoad

/-! # Slope and curvature bounds near the onset of a deficit -/

namespace SAIF
open Set Tube Tube.Strip

variable {τ L m : ℝ} {X : ℝ → State}

theorem shape_bands (hτ : τ ∈ Icc (14:ℝ) 87) (hL : L ∈ Icc (33/100:ℝ) (36/100))
    (hx : LoadBounds τ L X) : Shape τ L X := by
  have H := (near_record hτ hL hx).right
  constructor
  · have B : -(snapshot L (coord (X (τ+52/100)))).velocity ∈ Ioo (tick 7) (tick 50) :=
      H _ ⟨by linarith,by linarith [hτ.2]⟩ ⟨520,520,.falling,7,50⟩ (by decide)
        (by change τ+52/100-τ ∈ Icc (tick 520) (tick 520)
            norm_num [tick])
    rw [(as_field _ _).1] at B
    norm_num [tick] at B
    linarith only [B.1]
  · have B := H.rise (a := 600) (b := 600) (lo := 4) (hi := 40) (by decide)
      (t := τ+6/10) ⟨by linarith,by linarith [hτ.2]⟩ (by norm_num [tick])
    norm_num [tick] at B ⊢
    exact B.1.le
  · intro t ht
    have B := H.bend (a := 300) (b := 595) (lo := 230) (hi := 1100) (by decide)
      (t := t) ⟨by linarith [ht.1],by linarith [ht.2,hτ.2]⟩
      (by constructor <;> norm_num [tick] <;> linarith [ht.1,ht.2])
    norm_num [tick] at B ⊢
    exact ⟨B.1.le,B.2.le⟩
  · intro t ht
    have B := H.bend (a := 500) (b := 650) (lo := 120) (hi := 530) (by decide)
      (t := t) ⟨by linarith [ht.1],by linarith [ht.2,hτ.2]⟩
      (by constructor <;> norm_num [tick] <;> linarith [ht.1,ht.2])
    norm_num [tick] at B ⊢
    exact ⟨B.1.le,B.2.le⟩
  · intro t ht
    have B := H.bend (a := 500) (b := 800) (lo := 20) (hi := 530) (by decide)
      (t := t) ⟨by linarith [ht.1],by linarith [ht.2,hτ.2]⟩
      (by constructor <;> norm_num [tick] <;> linarith [ht.1,ht.2])
    norm_num [tick] at B ⊢
    exact ⟨B.1.le,B.2.le⟩
  · intro t ht
    have B := H.rise (a := 650) (b := 700) (lo := 18) (hi := 60) (by decide)
      (t := t) ⟨by linarith [ht.1],by linarith [ht.2,hτ.2]⟩
      (by constructor <;> norm_num [tick] <;> linarith [ht.1,ht.2])
    norm_num [tick] at B ⊢
    exact B.1.le
  · intro t ht
    have B := H.rise (a := 700) (b := 750) (lo := 29) (hi := 70) (by decide)
      (t := t) ⟨by linarith [ht.1],by linarith [ht.2,hτ.2]⟩
      (by constructor <;> norm_num [tick] <;> linarith [ht.1,ht.2])
    norm_num [tick] at B ⊢
    exact B.1.le
  · intro t ht
    have B := H.rise (a := 750) (b := 900) (lo := 38) (hi := 100) (by decide)
      (t := t) ⟨by linarith [ht.1],by linarith [ht.2,hτ.2]⟩
      (by constructor <;> norm_num [tick] <;> linarith [ht.1,ht.2])
    norm_num [tick] at B ⊢
    exact ⟨B.1.le,B.2.le⟩

theorem away_from_edge (hτ : τ ∈ Icc (14:ℝ) 87) (hL : L ∈ Icc (33/100:ℝ) (36/100))
    (hx : LoadBounds τ L X) : 9/5 < X (τ+3/10) 1 := by
  have H := (near_record hτ hL hx).right
  have B := H.output (a := 300) (b := 300) (lo := 1800) (hi := 1900) (by decide)
    (t := τ+3/10) ⟨by linarith,by linarith [hτ.2]⟩ (by norm_num [tick])
  norm_num [tick] at B
  exact B.1

theorem crossing_duration {a b d : ℝ} (ha : a < m) (hb : m < b)
    (left : 23/200*(a-m)^2 ≤ d ∧ d ≤ 11/20*(a-m)^2)
    (right : 1/20*(b-m)^2 ≤ d ∧ d ≤ 53/200*(b-m)^2) :
    43/4*d ≤ (b-a)^2 ∧ (b-a)^2 ≤ 56*d := by
  constructor
  · rcases le_total (36*(m-a)) (25*(b-m)) with first | second
    · have step := pow_le_pow_left₀ (by linarith : 0 ≤ 61*(m-a))
        (by linarith : 61*(m-a) ≤ 25*(b-a)) 2
      linarith only [step,left.2,sq_nonneg (m-a)]
    · have step := pow_le_pow_left₀ (by linarith : 0 ≤ 61*(b-m))
        (by linarith : 61*(b-m) ≤ 36*(b-a)) 2
      linarith only [step,right.2,sq_nonneg (b-m)]
  · linarith only [left.1,right.1,sq_nonneg (3*(m-a)-2*(b-m)),sq_nonneg (a-m)]

end SAIF
