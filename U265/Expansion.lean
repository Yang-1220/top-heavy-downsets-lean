import U265.Transfer
import U265.Hall
import U265.Sum

/-! Descend from the top Hall condition, then sum all positive ranks. -/
namespace U265
variable {α : Type*} [DecidableEq α]

/-- An integer form of one transfer with the exact numerator at the next rank. -/
theorem descent_step (K : Finset (Finset α)) (k A : ℕ) (hA : 0 < A)
    (hK : Closed K) (hpos : ∀ x ∈ level K k, 0 < deg K k x)
    (hex : ∀ S ⊆ level K (k+1), A * S.card ≤ (k+2) * (nbr K (k+1) S).card)
    (E : Finset (Finset α)) (hE : E ⊆ level K k) :
    (A+1) * E.card ≤ (k+1) * (nbr K k E).card := by
  have hden : 0 < (k : ℝ) + 2 := by positivity
  have h := hall_transfer K k (A / (k + 2 : ℝ)) (by positivity) hK hpos
    (fun S hS => by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden, mul_comm _ ((k : ℝ) + 2)]
      exact_mod_cast hex S hS) E hE
  rw [mul_div_cancel₀ _ hden.ne', add_comm (1 : ℝ)] at h
  exact_mod_cast h

/-- Every subfamily at every rank below the top has the optimal expansion.
The natural-number statement has no divisions and includes rank zero. -/
theorem expansion (T : Finset (Finset α)) (r : ℕ) (hu : Uniform T r) (hh : Heavy T)
    (i : ℕ) (hi : i < r) :
    ∀ E ⊆ level (down T) i,
      (2*r-1-i) * E.card ≤ (i+1) * (nbr (down T) i E).card := by
  have hr : 0 < r := by omega
  have hi' : i ≤ r-1 := by omega
  clear hi
  induction hi' using Nat.decreasingInduction with
  | self =>
    intro E hE
    have hu' : Uniform T (r-1+1) := by rwa [Nat.sub_add_cancel hr]
    rw [show 2*r-1-(r-1) = r-1+1 by omega]
    exact Nat.mul_le_mul_left _ (hall_base T (r-1) hu' hh E hE)
  | of_succ k hk ih =>
    intro E hE
    rw [show 2*r-1-k = 2*r-1-(k+1)+1 by omega]
    exact descent_step (down T) k _ (by omega) (closed_down T)
      (deg_pos T hu (by omega)) ih E hE

/-- Formula (1), with the division in the reals. -/
theorem neighborhood_bound (T : Finset (Finset α)) (r : ℕ) (hu : Uniform T r) (hh : Heavy T)
    (i : ℕ) (hi : i < r) (E : Finset (Finset α)) (hE : E ⊆ level (down T) i) :
    ((2*r-1-i : ℕ) : ℝ) / (i+1 : ℝ) * E.card ≤ (nbr (down T) i E).card := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < i + 1),
    mul_comm _ ((i : ℝ) + 1)]
  exact_mod_cast expansion T r hu hh i hi E hE

theorem level_growth (T : Finset (Finset α)) (r : ℕ) (hu : Uniform T r) (hh : Heavy T)
    (i : ℕ) (hi : i < r) :
    (2*r-1-i) * (level (down T) i).card ≤ (i+1) * (level (down T) (i+1)).card := by
  refine (expansion T r hu hh i hi _ (Finset.Subset.refl _)).trans ?_
  exact Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _))

/-- Normalized level bound, cross-multiplied. -/
theorem normalized (T : Finset (Finset α)) (r : ℕ) (hr : 0 < r)
    (hu : Uniform T r) (hh : Heavy T) (i : ℕ) (hi : i ≤ r) :
    Nat.choose (2*r-1) r * (level (down T) i).card ≤ Nat.choose (2*r-1) i * T.card :=
  normalized_level_bound T r hr hu (level_growth T r hu hh) i hi

/-- Conjecture 12 with the positive binomial denominator cleared. -/
theorem conjecture12_nat (T : Finset (Finset α)) (r : ℕ) (hr : 0 < r)
    (hu : Uniform T r) (hh : Heavy T) :
    Nat.choose (2*r-1) r * (down T).card ≤ Nat.choose (2*r-1) r +
      (2^(2*r-2) - 1 + Nat.choose (2*r-1) r) * T.card :=
  sum_bound T r hr hu (level_growth T r hu hh)

end U265
