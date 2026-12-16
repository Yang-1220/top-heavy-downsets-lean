import U265.Expansion
import U265.Sharp

/-!
# Conjecture 12, as printed, and optimality

The ground type is arbitrary. The last formulation for Fin n unfolds the
ideal, the rank condition and heaviness so the statement can be read
without referring to any local definition.
-/
namespace U265

/-- Multiplying the journal expression by the denominator gives the exact
integer right-hand side. In particular the subtraction by one does not truncate. -/
theorem clear_denominator (r t : ℕ) (hr : 0 < r) :
    (Nat.choose (2*r-1) r : ℝ) *
        ((1 + ((2 : ℝ)^(2*r-2) - 1) / Nat.choose (2*r-1) r) * t + 1) =
      ((Nat.choose (2*r-1) r + (2^(2*r-2) - 1 + Nat.choose (2*r-1) r) * t : ℕ) : ℝ) := by
  have hC : (0 : ℝ) < Nat.choose (2*r-1) r := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hp : 1 ≤ 2^(2*r-2) := Nat.one_le_pow _ 2 (by omega)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hp, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]
  field_simp
  ring

/-- Duffus–Howard–Leader, The width of downsets, §6, Conjecture 12. -/
theorem conjecture12 {α : Type*} [DecidableEq α] (T : Finset (Finset α)) (r : ℕ)
    (hr : 0 < r) (hu : Uniform T r) (hh : Heavy T) :
    ((down T).card : ℝ) ≤
      (1 + ((2 : ℝ)^(2*r-2) - 1) / Nat.choose (2*r-1) r) * T.card + 1 := by
  have hC : (0 : ℝ) < Nat.choose (2*r-1) r := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  apply le_of_mul_le_mul_left _ hC
  rw [clear_denominator r T.card hr, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (conjecture12_nat T r hr hu hh)

/-- Fully expanded statement on the Boolean lattice of an arbitrary finite
ground set of size n. The parameter t is explicit and may be zero. -/
theorem dhl_conjecture12 (n r t : ℕ) (hr : 0 < r)
    (T : Finset (Finset (Fin n))) (ht : T.card = t)
    (hu : ∀ x ∈ T, x.card = r)
    (hh : ∀ A ⊆ T.biUnion (fun x => x.powerset),
      IsAntichain (· ⊆ ·) (↑A : Set (Finset (Fin n))) → A.card ≤ t) :
    ((T.biUnion (fun x => x.powerset)).card : ℝ) ≤
      (((2 : ℝ)^(2*r-2) - 1) / Nat.choose (2*r-1) r + 1) * t + 1 := by
  subst t
  rw [add_comm (_ / _) 1]
  exact conjecture12 T r hr hu hh

/-- There is also no need to use a negative binomial index at rank zero. -/
theorem zero_rank {α : Type*} [DecidableEq α] (T : Finset (Finset α))
    (hu : Uniform T 0) : (down T).card ≤ 1 := by
  have h : ∀ x ∈ down T, x = ∅ := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_down.mp hx
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((Finset.card_le_card hxy).trans_eq
      (hu y hy)))
  exact Finset.card_le_one.mpr (fun x hx y hy => (h x hx).trans (h y hy).symm)

/-- Real-valued attainment for every positive number of complete blocks. -/
theorem sharp_real (r b : ℕ) (hr : 0 < r) (hb : 0 < b) :
    ∃ T : Finset (Finset (Fin b × Fin (2*r-1))), Uniform T r ∧ Heavy T ∧
      T.card = b * Nat.choose (2*r-1) r ∧
      ((down T).card : ℝ) = (1 + ((2 : ℝ)^(2*r-2) - 1) / Nat.choose (2*r-1) r) * T.card + 1 := by
  let T := Blocks.family b (2*r-1) r
  refine ⟨T, Blocks.uniform _ _ _, Blocks.heavy r b hr, Blocks.card_family hr, ?_⟩
  have hC : (0 : ℝ) < Nat.choose (2*r-1) r := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  apply mul_left_cancel₀ hC.ne'
  rw [clear_denominator r T.card hr, ← Nat.cast_mul]
  exact congrArg (Nat.cast : ℕ → ℝ) (Blocks.attains r b hr hb)

/-- Every smaller slope fails on a heavy family for each positive block count. -/
theorem optimal (r b : ℕ) (hr : 0 < r) (hb : 0 < b) (c : ℝ)
    (hc : c < 1 + ((2 : ℝ)^(2*r-2) - 1) / Nat.choose (2*r-1) r) :
    ∃ T : Finset (Finset (Fin b × Fin (2*r-1))), Uniform T r ∧ Heavy T ∧
      T.card = b * Nat.choose (2*r-1) r ∧ c * T.card + 1 < ((down T).card : ℝ) := by
  obtain ⟨T,hu,hh,ht,heq⟩ := sharp_real r b hr hb
  have htpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr
    (ht.symm ▸ (Nat.mul_pos hb (Nat.choose_pos (by omega))))
  refine ⟨T,hu,hh,ht,?_⟩
  rw [heq]
  exact add_lt_add_right (mul_lt_mul_of_pos_right hc htpos) _

end U265
