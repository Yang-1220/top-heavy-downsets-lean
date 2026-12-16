import U265.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# From consecutive-level expansion to the cardinality bound

All comparisons of normalized levels are cross-multiplied in the naturals.
The rank-zero contribution is bounded separately, so the proof also covers
the empty family.
-/

namespace U265

open Finset

private theorem split_range (f : ℕ → ℕ) (r : ℕ) :
    ∑ i ∈ range (r + 1), f i = f 0 + ∑ i ∈ Icc 1 r, f i := by
  rw [← sum_range_add_sum_Ico f (show 1 ≤ r + 1 from Nat.succ_pos r), sum_range_one,
    Ico_add_one_right_eq_Icc]

/-- The lower half of row `2 * r - 1`, omitting rank zero and adding rank `r`. -/
theorem binom_sum (r : ℕ) (hr : 0 < r) :
    ∑ i ∈ Icc 1 r, Nat.choose (2 * r - 1) i =
      2 ^ (2 * r - 2) - 1 + Nat.choose (2 * r - 1) r := by
  have hhalf := Nat.sum_range_choose_halfway (r - 1)
  rw [show r - 1 + 1 = r by omega, show 2 * (r - 1) + 1 = 2 * r - 1 by omega,
    ← sum_range_add_sum_Ico _ (show 1 ≤ r from hr), sum_range_one, Nat.choose_zero_right] at hhalf
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top hr, show 2 * r - 2 = 2 * (r - 1) by omega,
    pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl, ← hhalf, Nat.add_sub_cancel_left]

-- This step uses positivity of n - i, with no positivity requirement on u or v.
private theorem normalized_step {n i u v C t : ℕ} (hi : i < n)
    (h : (n - i) * u ≤ (i + 1) * v) (hnext : C * v ≤ n.choose (i + 1) * t) :
    C * u ≤ n.choose i * t := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.sub_pos_of_lt hi)
  calc
    (n - i) * (C * u) = C * ((n - i) * u) := Nat.mul_left_comm _ _ _
    _ ≤ C * ((i + 1) * v) := Nat.mul_le_mul_left _ h
    _ = (i + 1) * (C * v) := Nat.mul_left_comm _ _ _
    _ ≤ (i + 1) * (n.choose (i + 1) * t) := Nat.mul_le_mul_left _ hnext
    _ = (n - i) * (n.choose i * t) := by
      rw [Nat.mul_left_comm, ← Nat.mul_assoc, Nat.choose_succ_right_eq,
        Nat.mul_assoc, Nat.mul_left_comm]

variable {α : Type*} [DecidableEq α]

/-- Each normalized level is bounded above by the normalized top level. -/
theorem normalized_level_bound (T : Finset (Finset α)) (r : ℕ) (hr : 0 < r)
    (hu : Uniform T r)
    (h : ∀ i < r, (2 * r - 1 - i) * (level (down T) i).card ≤
      (i + 1) * (level (down T) (i + 1)).card)
    (i : ℕ) (hi : i ≤ r) :
    Nat.choose (2 * r - 1) r * (level (down T) i).card ≤
      Nat.choose (2 * r - 1) i * T.card := by
  induction hi using Nat.decreasingInduction with
  | self => rw [level_top T r hu]
  | of_succ j hj ih => exact normalized_step (by omega) (h j hj) ih

/-- Partition the downset by cardinality, separating the empty face. -/
theorem card_down_eq_sum_levels (T : Finset (Finset α)) (r : ℕ) (hu : Uniform T r) :
    (down T).card = (level (down T) 0).card + ∑ i ∈ Icc 1 r, (level (down T) i).card := by
  rw [← split_range (fun i => (level (down T) i).card) r]
  refine card_eq_sum_card_fiberwise (f := Finset.card) ?_
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_down.mp hx
  exact mem_range.mpr (Nat.lt_succ_of_le ((card_le_card hxy).trans_eq (hu y hy)))

/-- The size estimate in integer form, from expansion at each full level. -/
theorem sum_bound (T : Finset (Finset α)) (r : ℕ) (hr : 0 < r) (hu : Uniform T r)
    (h : ∀ i < r, (2 * r - 1 - i) * (level (down T) i).card ≤
      (i + 1) * (level (down T) (i + 1)).card) :
    Nat.choose (2 * r - 1) r * (down T).card ≤ Nat.choose (2 * r - 1) r +
      (2 ^ (2 * r - 2) - 1 + Nat.choose (2 * r - 1) r) * T.card := by
  have hz : (level (down T) 0).card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    rw [card_eq_zero.mp (mem_level.mp hx).2, card_eq_zero.mp (mem_level.mp hy).2]
  rw [card_down_eq_sum_levels T r hu, Nat.mul_add, mul_sum, ← binom_sum r hr, sum_mul]
  refine Nat.add_le_add ((Nat.mul_le_mul_left _ hz).trans_eq (Nat.mul_one _)) ?_
  exact sum_le_sum fun i hi => normalized_level_bound T r hr hu h i (mem_Icc.mp hi).2

end U265
