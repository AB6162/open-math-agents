import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H1_R1

import Mathlib.Tactic

/-!
Reduction of the step `R1.H1.R2.H1.R1.H2`
(`4 * sum_{2^(m-2) <= n < 2^(m-1)} g n <= A(m)`): the dyadic range is cut at
`3 * 2^(m-3)` (the midpoint, since `2^(m-2) < 3 * 2^(m-3) < 2^(m-1)`); each part
is asked to carry an eighth of the cumulative 2-group count. `main` is the `Ico`
split plus `omega`.

Numerics (OEIS A000001, n <= 2047): both eighth-bounds hold for m = 9..11 with
growing margin (m = 11: 8 * lower = 84262520 <= A(11) = 49497920263, 8 * upper =
9074184). Neither alone gives the step.
-/

open Filter
open scoped BigOperators

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H1_R1_H2_R1

open Erdos1160

/-- Orders in `[2^(m-2), 3 * 2^(m-3))` carry at most an eighth of the count. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    8 * (∑ n ∈ Finset.Ico (2 ^ (m - 2)) (3 * 2 ^ (m - 3)), g n)
      ≤ ∑ k ∈ Finset.range m, g (2 ^ k)

/-- Orders in `[3 * 2^(m-3), 2^(m-1))` carry at most an eighth of it. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    8 * (∑ n ∈ Finset.Ico (3 * 2 ^ (m - 3)) (2 ^ (m - 1)), g n)
      ≤ ∑ k ∈ Finset.range m, g (2 ^ k)

/-- The dyadic range `[2^(m-2), 2^(m-1))` splits at `3 * 2^(m-3)`. -/
lemma dyadic_split {m : ℕ} (hm : 3 ≤ m) :
    (∑ n ∈ Finset.Ico (2 ^ (m - 2)) (2 ^ (m - 1)), g n)
      = (∑ n ∈ Finset.Ico (2 ^ (m - 2)) (3 * 2 ^ (m - 3)), g n)
        + (∑ n ∈ Finset.Ico (3 * 2 ^ (m - 3)) (2 ^ (m - 1)), g n) := by
  have hx : 2 ^ (m - 2) = 2 * 2 ^ (m - 3) := by
    rw [show m - 2 = (m - 3) + 1 by omega, pow_succ]
    ring
  have hy : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
    ring
  have hpos : 0 < 2 ^ (m - 3) := by positivity
  have h3 : 3 * 2 ^ (m - 3) = 2 ^ (m - 2) + 2 ^ (m - 3) := by
    rw [hx]
    ring
  have h1 : 2 ^ (m - 2) ≤ 3 * 2 ^ (m - 3) := by
    rw [h3]
    omega
  have h2 : 3 * 2 ^ (m - 3) ≤ 2 ^ (m - 1) := by
    rw [h3, hy]
    omega
  rw [← Finset.sum_Ico_consecutive (fun n => g n) h1 h2]

theorem main : H1 → H2 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H1_R1.H2
  filter_upwards [h1, h2, eventually_ge_atTop 3] with m hm1 hm2 hm
  rw [dyadic_split hm]
  omega

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H1_R1_H2_R1
