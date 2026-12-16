import U265.Basic

namespace U265

/-- Weighted neighborhood counting, in the majorant form of (3). The left
weights may be signed. On the right, any nonnegative bound for every
neighbor's weight suffices, including zero at an isolated vertex. -/
theorem weighted {ι κ : Type*} (Q : Finset ι) (B : Finset κ)
    (rel : ι → κ → Prop) [DecidableRel rel] (a : ℝ) (ha : 0 < a)
    (H : ι → ℝ) (L : κ → ℝ)
    (hex : ∀ S ⊆ Q, a * (S.card : ℝ) ≤
      ((B.filter (fun b => ∃ q ∈ S, rel q b)).card : ℝ))
    (hL : ∀ b ∈ B, 0 ≤ L b)
    (hbound : ∀ q ∈ Q, ∀ b ∈ B, rel q b → H q ≤ L b) :
    a * ∑ q ∈ Q, H q ≤ ∑ b ∈ B, L b := by
  classical
  induction Q using Finset.eraseInduction generalizing H L with | _ Q ih =>
  rcases Q.eq_empty_or_nonempty with rfl | hQ
  · rw [Finset.sum_empty, mul_zero]
    exact Finset.sum_nonneg hL
  obtain ⟨x, hx, hmin⟩ := Q.exists_min_image H hQ
  -- Remove one constant layer on Q and precisely its neighborhood in B.
  let t := max 0 (H x)
  let d : κ → ℝ := fun b => if ∃ q ∈ Q, rel q b then t else 0
  have hd : ∀ b ∈ B, d b ≤ L b := by
    intro b hb
    unfold d
    split
    next h =>
      obtain ⟨q, hq, hqb⟩ := h
      exact max_le (hL b hb) ((hmin q hq).trans (hbound q hq b hb hqb))
    next => exact hL b hb
  have hbase : a * (∑ _q ∈ Q, t) ≤ ∑ b ∈ B, d b := by
    unfold d
    rw [← Finset.sum_filter (fun b => ∃ q ∈ Q, rel q b) (fun _ => t),
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hex Q (Finset.Subset.refl Q)) (le_max_left _ _)
  -- The minimum vertex has nonpositive residual weight and can be erased.
  have hdrop : (∑ q ∈ Q, (H q - t)) ≤ ∑ q ∈ Q.erase x, (H q - t) := by
    rw [← Finset.add_sum_erase Q (fun q => H q - t) hx]
    exact add_le_of_nonpos_left (sub_nonpos.mpr (le_max_right _ _))
  have hrest : a * (∑ q ∈ Q.erase x, (H q - t)) ≤ ∑ b ∈ B, (L b - d b) := by
    refine ih x hx (fun q => H q - t) (fun b => L b - d b)
      (fun S hS => hex S (hS.trans (Finset.erase_subset _ _)))
      (fun b hb => sub_nonneg.mpr (hd b hb)) ?_
    intro q hq b hb hqb
    have hqQ := (Finset.mem_erase.mp hq).2
    have hnb : ∃ q ∈ Q, rel q b := ⟨q, hqQ, hqb⟩
    simp only [d, if_pos hnb]
    exact sub_le_sub (hbound q hqQ b hb hqb) le_rfl
  have hsum := add_le_add ((mul_le_mul_of_nonneg_left hdrop ha.le).trans hrest) hbase
  rwa [Finset.sum_sub_distrib, Finset.sum_sub_distrib, mul_sub,
    sub_add_cancel, sub_add_cancel] at hsum

end U265
