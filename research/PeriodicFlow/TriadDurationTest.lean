import PeriodicFlow.TriadDuration
open PeriodicFlow

example {n L : ℕ} {a C : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hc : 0 < C)
    (hn : 0 < n) (wide : (L:ℝ)+1 ≤ n) (room : (1+a)/2 * (n + (L:ℝ) + 1) < n)
    (drift : Real.exp (16*C)*4*(2*((L:ℝ)+2))^2*C ≤ (1-a)/80*n)
    (fit : C/(n:ℝ)^2 < window (2*((L:ℝ)+2))) :
    durationChain n L a C :=
  triad_duration_at ha ha' hc hn wide room drift fit

example {a C : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hc : 0 < C) (B : ℝ) (L : ℕ) :
    ∃ n : ℕ, B < (n:ℝ) ∧ 0 < n ∧ durationChain n L a C :=
  triad_duration_chain ha ha' hc B L

example (B : ℝ) : ∃ n : ℕ, B < (n:ℝ) ∧ 0 < n ∧ durationChain n 2 (999/1000) 10 :=
  triad_duration_chain (by norm_num) (by norm_num) (by norm_num) B 2

#print axioms triad_duration_at
#print axioms triad_duration_chain
