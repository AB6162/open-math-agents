import OMAReductions.R_GoldbachConjecture_goldbach_R3
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

-- Reduction GoldbachConjecture.goldbach.R3.H1.R2 of step GoldbachConjecture.goldbach.R3.H1
-- Credit: @AB6162

/-!
# R3.H1 from the Hardy-Littlewood asymptotic and a finite check

The step R3.H1 is T(n) > 3n/10 for every even n > 50000, where
T(n) = sum_{x<n} Lambda(x) Lambda(n-x).

This reduction isolates two hypotheses:

* H1: the explicit Hardy-Littlewood asymptotic
  |T(n) - n * S(n)| <= n/100 for n > 10^8, where S(n) uses the numerical
  constant 1.3203236316 (slightly below 2 C_2).  A power-saving form of
  this asymptotic follows from GRH for Dirichlet L-functions together
  with the Ratios Conjecture RC_D (Gou-Wang-Xu, arXiv:2611.18825,
  Theorem 1.1); both the explicit threshold and the explicit constant
  1/100 are quantitative strengthenings of that theorem.
* H2: the finite check T(n) > 3n/10 for 50000 < n <= 10^8.

The elementary singular-series lower bound S(n) >= 1.32 for even n is not
left as a hypothesis: it is proved below as `S_lower`.  Indeed every factor
(p-1)/(p-2) is at least 1, and 1.3203236316 > 1.32.

Then T(n) >= 1.32 n - 0.01 n = 1.31 n > 0.3 n for n > 10^8.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R3_H1_R2

open Finset ArithmeticFunction
open scoped BigOperators

private noncomputable def Lam (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n

private noncomputable def T (n : ℕ) : ℝ :=
  ∑ x ∈ Finset.Icc 1 (n - 1), Lam x * Lam (n - x)

private noncomputable def S (n : ℕ) : ℝ :=
  (1.3203236316 : ℝ) *
    ∏ p ∈ (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ∣ n),
      ((p : ℝ) - 1) / ((p : ℝ) - 2)

def H1 : Prop :=
  ∀ n : ℕ, 100000000 < n → Even n →
    |T n - (n : ℝ) * S n| ≤ (n : ℝ) / 100

def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → n ≤ 100000000 → Even n →
    (3 : ℝ) / 10 * (n : ℝ) < T n

/-- The singular series is at least `1.32` for every positive even `n`. -/
lemma S_lower : ∀ n : ℕ, 0 < n → Even n → (1.32 : ℝ) ≤ S n := by
  intro n hn he
  unfold S
  have hc : (1.32 : ℝ) ≤ 1.3203236316 := by norm_num
  have hp : (1 : ℝ) ≤
      ∏ p ∈ (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ∣ n),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.one_le_prod ?_
    intro p hp_mem
    simp only [Finset.mem_filter, Finset.mem_range] at hp_mem
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.2.1
    have hden : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have hnum : (p : ℝ) - 2 ≤ (p : ℝ) - 1 := by linarith
    exact (one_le_div hden).mpr hnum
  have hmul : (1.32 : ℝ) * 1 ≤
      1.3203236316 * ∏ p ∈ (Finset.range (n + 1)).filter
        (fun p => Nat.Prime p ∧ 2 < p ∧ p ∣ n), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    mul_le_mul hc hp (by norm_num) (by norm_num)
  simpa using hmul

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R3.H1 := by
  intro h1 h2 n hn he
  by_cases hle : n ≤ 100000000
  · exact h2 n hn hle he
  · have hbig : 100000000 < n := by omega
    have a := h1 n hbig he
    have b := S_lower n (by omega) he
    change (3 : ℝ) / 10 * (n : ℝ) < T n
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega)
    have hlow : (1.32 : ℝ) * (n : ℝ) - (n : ℝ) / 100 ≤ T n := by
      have habs := abs_le.mp a
      have hb : (1.32 : ℝ) * (n : ℝ) ≤ S n * (n : ℝ) :=
        mul_le_mul_of_nonneg_right b (le_of_lt hnpos)
      nlinarith [habs.1, hb]
    nlinarith [hlow, hnpos]

end OMA.R_GoldbachConjecture_goldbach_R3_H1_R2
