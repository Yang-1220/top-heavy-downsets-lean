import U265.Basic

/-! Two counts with the full upper degrees. Only the first count restricts
the upper side to the neighborhood of the given lower family. -/
namespace U265
open Finset
variable {α : Type*} [DecidableEq α]

/-- A weighted sum over incidences, counted once from each end. -/
theorem incidence (E Q : Finset (Finset α)) (f : Finset α → ℝ) :
    (∑ q ∈ Q, ∑ x ∈ E.filter (fun x => x ⊆ q), f x) =
      ∑ x ∈ E, ((Q.filter (fun q => x ⊆ q)).card : ℝ) * f x := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter (fun q => x ⊆ q) (fun _ => f x), sum_const, nsmul_eq_mul]

theorem filter_singleton (K : Finset (Finset α)) (i : ℕ) (x : Finset α) :
    (level K (i + 1)).filter (fun q => x ⊆ q) = nbr K i {x} := by
  ext q
  simp [nbr]

/-- No upper neighbor of x is lost in restricting to Q = N(E), if x belongs to E. -/
theorem filter_restrict (K E : Finset (Finset α)) (i : ℕ) {x : Finset α} (hx : x ∈ E) :
    (nbr K i E).filter (fun q => x ⊆ q) = nbr K i {x} := by
  ext q
  rw [mem_filter, mem_nbr, mem_nbr]
  simp only [mem_singleton, exists_eq_left]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, x, hx, h.2⟩, h.2⟩⟩

/-- The split charge D/d_x sums back to D on the full star of each x. -/
theorem charge_sum (K E : Finset (Finset α)) (k : ℕ) (D : ℝ)
    (hpos : ∀ x ∈ E, 0 < deg K k x) :
    (∑ q ∈ nbr K k E, ∑ x ∈ E.filter (fun x => x ⊆ q), D / deg K k x) =
      D * E.card := by
  rw [incidence, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro x hx
  rw [filter_restrict K E k hx]
  exact mul_div_cancel₀ D (Nat.cast_pos.mpr (hpos x hx)).ne'

theorem upper_sum (K Q : Finset (Finset α)) (k : ℕ) (w : Finset α → ℝ) :
    (∑ R ∈ level K (k + 2), ∑ q ∈ Q.filter (fun q => q ⊆ R), w q) =
      ∑ q ∈ Q, (deg K (k+1) q : ℝ) * w q := by
  rw [incidence]
  apply sum_congr rfl
  intro q _
  rw [filter_singleton K (k+1) q]
  rfl

end U265
