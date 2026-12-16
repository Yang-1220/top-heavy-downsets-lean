import U265.Basic
import Mathlib.Tactic.FieldSimp

/-! Sharp pointwise inequality underlying the transfer. Here l represents k + 1. -/
namespace U265

/-- The exact square remainder in the positive branch, before taking the positive part. -/
theorem square_identity {a l m D : ℝ} (hm : 0 < m) (hD : 0 < D)
    (hd : D = 1 + (l + 1) * a) :
    (m - 1 - a) * (D / m - (1 + a) / D) - a * l * (1 - (1 + a) / D) =
      -((1 + a) * (m - D)^2) / (m * D) := by
  rw [show a * l = D - 1 - a by linarith]
  field_simp
  ring

/-- The scalar estimate also works if the untruncated weight is nonpositive. -/
theorem scalar_bound {a l m D s : ℝ} (ha : 0 < a) (hl : 0 < l) (hm : 0 < m)
    (hd : D = 1 + (l + 1) * a) (hs : s + 1 ≤ m) :
    (s - a) * max 0 (D / m - (1 + a) / D) ≤ a * l * (1 - (1 + a) / D) := by
  have hD : 0 < D := hd.symm ▸ (by positivity : 0 < 1 + (l + 1) * a)
  rcases le_total 0 (D / m - (1 + a) / D) with hp | hp
  · rw [max_eq_right hp]
    refine (mul_le_mul_of_nonneg_right (show s - a ≤ m - 1 - a by linarith) hp).trans ?_
    apply sub_nonpos.mp
    rw [square_identity hm hD hd]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  · have hc : (1 + a) / D ≤ 1 := by
      rw [div_le_iff₀ hD]
      linarith [mul_pos hl ha]
    rw [max_eq_left hp, mul_zero]
    exact mul_nonneg (mul_pos ha hl).le (sub_nonneg.mpr hc)

/-- Combine the sibling sum and scalar estimate on one edge. -/
theorem edge_bound {a l c u n s w v : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hn : n ≤ l) (hsib : u - n * c + w ≤ v) (hsc : (s - a) * w ≤ a * l * (1 - c)) :
    a * (u - l) + s * w ≤ a * v := by
  have h : u - l * c + w ≤ v := by
    linarith [mul_le_mul_of_nonneg_right hn hc]
  linarith only [mul_le_mul_of_nonneg_left h ha.le, hsc]

end U265
