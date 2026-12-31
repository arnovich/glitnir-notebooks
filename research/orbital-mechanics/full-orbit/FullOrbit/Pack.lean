import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous checks of integer coefficients

Pack signed coefficients in base B = 2^(k+1). A bias of 2^k − 1 in
each digit prevents borrowing. The top bit in that digit is set exactly
for a strictly positive coefficient. The norm bound excludes carries.
-/
namespace FullOrbit.Pack
open Finset

def base (k : ℕ) := 2^(k+1)

def rep (k n : ℕ) := (base k ^ n - 1) / (base k - 1)

def check (k n : ℕ) (e : ℤ) : Bool :=
  let v := rep k n
  let mask := 2^k * v
  let data := (e + ↑((2^k-1)*v : ℕ)).toNat
  (data &&& mask) == mask

private lemma big (k : ℕ) : 1 < base k := by
  unfold base
  exact Nat.one_lt_pow (by omega) (by decide)

private lemma geometric (k n : ℕ) : rep k n = ∑ i ∈ range n, base k ^ i := by
  have b := big k
  have a : (∑ i ∈ range n, base k ^ i) * (base k - 1) + 1 = base k ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,Nat.mul_sub_one (base k ^ n),pow_succ]
      have h := Nat.le_mul_of_pos_right (base k ^ n) (by omega : 0 < base k)
      omega
  unfold rep
  rw [← a,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]

def digits (k n : ℕ) (a : ℕ → ℕ) := ∑ i ∈ range n, a i * (base k)^i

private lemma head (k n : ℕ) (a : ℕ → ℕ) :
    digits k (n+1) a = a 0 + base k * digits k n (fun i => a (i+1)) := by
  unfold digits
  rw [sum_range_succ',mul_sum,add_comm]
  simp only [pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

private lemma mask_head (k n : ℕ) :
    2^k * rep k (n+1) = 2^k + base k * (2^k * rep k n) := by
  simp only [geometric,mul_sum]
  simpa only [digits,mul_sum] using head k n (fun _ => 2^k)

private lemma high {k a u v : ℕ} (ha : a < base k)
    (h : ((a + base k * u) &&& (2^k + base k*v)) = 2^k + base k*v) :
    2^k ≤ a ∧ (u &&& v) = v := by
  have pp := Nat.two_pow_pos k
  have p : 0 < base k := lt_trans Nat.zero_lt_one (big k)
  have he : base k = 2^k * 2 := pow_succ _ _
  have lt : 2^k < base k := by omega
  constructor
  · have hh := congrArg (fun x : ℕ => x.testBit k) h
    rw [Nat.testBit_and] at hh
    simp only [Nat.testBit_eq_decide_div_mod_eq,he,mul_assoc,
      Nat.add_mul_div_left _ _ pp,Nat.div_self pp,Nat.add_mul_mod_self_left] at hh
    by_contra! hlt
    rw [Nat.div_eq_of_lt hlt] at hh
    simp at hh
  have hh := congrArg (fun x : ℕ => x / 2^(k+1)) h
  simp only [Nat.and_div_two_pow] at hh
  change ((a + base k*u) / base k &&& (2^k + base k*v) / base k) =
    (2^k + base k*v) / base k at hh
  simpa only [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt lt,
    zero_add] using hh

private lemma digits_pos (k n : ℕ) (a : ℕ → ℕ)
    (b : ∀ i < n, a i < base k)
    (h : (digits k n a &&& (2^k * rep k n)) = 2^k * rep k n) :
    ∀ i < n, 2^k ≤ a i := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [head,mask_head] at h
    obtain ⟨hl,hr⟩ := high (b 0 (Nat.zero_lt_succ n)) h
    intro i hi
    cases i with
    | zero => exact hl
    | succ i =>
      exact ih (fun i => a (i+1)) (fun j hj => b _ (by omega)) hr i (by omega)

theorem check_positive {k n : ℕ} (a : ℕ → ℤ)
    (b : ∀ i < n, |a i| < (2:ℤ)^k)
    (h : check k n (∑ i ∈ range n, a i * (base k : ℤ)^i) = true) :
    ∀ i < n, 0 < a i := by
  let m := (2^k-1 : ℕ)
  let d (i : ℕ) := (a i + (m : ℤ)).toNat
  have pm : (m:ℤ) = 2^k-1 := by unfold m; rw [Nat.cast_sub (Nat.two_pow_pos k)]; norm_cast
  have hd (i : ℕ) (hi : i < n) : (d i : ℤ) = a i + (m : ℤ) := by
    have := (abs_lt.mp (b i hi)).1
    exact Int.toNat_of_nonneg (by omega)
  have bd (i : ℕ) (hi : i < n) : d i < base k := by
    have hh := (abs_lt.mp (b i hi)).2
    have eq := hd i hi
    have hb : (base k : ℤ) = 2^k*2 := by simp [base,pow_succ]
    omega
  have enc : (∑ i ∈ range n, a i * (base k : ℤ)^i) + ↑(m * rep k n) =
      (digits k n d : ℤ) := by
    unfold digits
    rw [geometric,mul_sum,Nat.cast_sum,← sum_add_distrib,Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,hd i (mem_range.mp hi),add_mul]
  change (((_ + ↑(m * rep k n) : ℤ).toNat &&& (2^k * rep k n)) == 2^k * rep k n) = true at h
  rw [enc,Int.toNat_natCast,beq_iff_eq] at h
  intro i hi
  have hh := digits_pos k n d bd h i hi
  have he := hd i hi
  have ph : (2:ℤ)^k ≤ (d i:ℤ) := by exact_mod_cast hh
  omega

end FullOrbit.Pack
