import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

-- Reduction GoldbachConjecture.goldbach.R2.H2.R1.H1.R1 of step
-- GoldbachConjecture.goldbach.R2.H2.R1.H1
-- Credit: @AB6162

/-!
# Isolating the analytic input of the truncated singular series

The step `R2.H2.R1.H1` is
`M_D(n) > 1` for every even `n > 50000`, where
`D = floor(sqrt(n / floor(sqrt(sqrt n))))` and
`M_D(n) = -sum_{d <= D, (d,n)=1} mu(d) log d / phi(d)`.

This reduction isolates the two genuinely missing pieces:

* `H1`: the analytic RH-Goldston-Yildirim estimate with an explicit constant,
  `M_D(n) > 1.32 - 10 / sqrt(D)` for `n > 10^8`.  This is the statement that
  requires Perron's formula and the analytic continuation of
  `sum mu(d)/(phi(d)d^s)`, which is not in Mathlib.
* `H2`: the elementary arithmetic comparison `10 / sqrt(D) <= 0.32`.
* `H3`: the finite check `M_D(n) > 1` for `50000 < n <= 10^8`.

The proof is a case split: `H3` covers the finite range, and `H1 + H2` give
`M_D(n) > 1.32 - 0.32 = 1` in the tail.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1

open Finset ArithmeticFunction

/-- The short-divisor cutoff `D ~ n^(3/8)`. -/
private noncomputable def D (n : ℕ) : ℕ :=
  Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))

/-- The truncated Mobius-totient sum `M_D(n)`. -/
private noncomputable def M (n : ℕ) : ℝ :=
  -(∑ d ∈ (Finset.Icc 1 (D n)).filter (fun d => Nat.Coprime d n),
    (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ))

/-- Analytic RH-Goldston-Yildirim estimate with explicit constant. -/
def H1 : Prop :=
  ∀ n : ℕ, 100000000 < n → Even n →
    (1.32 : ℝ) - 10 / Real.sqrt (D n : ℝ) < M n

/-- Arithmetic threshold: the error is below `0.32`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100000000 < n → Even n →
    10 / Real.sqrt (D n : ℝ) ≤ (0.32 : ℝ)

/-- Finite check up to `10^8`. -/
def H3 : Prop :=
  ∀ n : ℕ, 50000 < n → n ≤ 100000000 → Even n → (1 : ℝ) < M n

theorem main : H1 → H2 → H3 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1 := by
  intro h1 h2 h3 n hn he
  by_cases hle : n ≤ 100000000
  · exact h3 n hn hle he
  · have hbig : 100000000 < n := by omega
    have a := h1 n hbig he
    have b := h2 n hbig he
    change (1 : ℝ) < M n
    linarith

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1
