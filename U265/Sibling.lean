import U265.Basic

/-!
# Sibling injections

For a flag `X ⊆ q ⊆ R` in three consecutive levels, replacing the extra point of
`q` over `X` by the extra point of `R` over `q` gives a second middle face.
Its intersection and union with `q` recover the two ends of the flag.
-/

namespace U265

open Finset

variable {α : Type*} [DecidableEq α] {K E : Finset (Finset α)}
  {X q R : Finset α} {k : ℕ}

private def sibling (X q R : Finset α) : Finset α := X ∪ (R \ q)

private theorem sibling_inter (hxq : X ⊆ q) :
    sibling X q R ∩ q = X := by
  rw [sibling, union_inter_distrib_right, inter_eq_left.mpr hxq, sdiff_inter_self, union_empty]

private theorem sibling_union (hxq : X ⊆ q) (hqr : q ⊆ R) :
    q ∪ sibling X q R = R := by
  rw [sibling, ← union_assoc, union_eq_left.mpr hxq, union_sdiff_of_subset hqr]

private theorem sibling_info (hK : Closed K) (hx : X ∈ level K k)
    (hq : q ∈ level K (k + 1)) (hR : R ∈ level K (k + 2))
    (hxq : X ⊆ q) (hqr : q ⊆ R) :
    sibling X q R ∈ level K (k + 1) ∧ sibling X q R ≠ q ∧ sibling X q R ⊆ R := by
  have hs : sibling X q R ⊆ R := union_subset (hxq.trans hqr) sdiff_subset
  refine ⟨mem_level.mpr ⟨hK (mem_level.mp hR).1 hs, ?_⟩, ?_, hs⟩
  · have hd : Disjoint X (R \ q) := disjoint_sdiff.mono_left hxq
    rw [sibling, card_union_of_disjoint hd, card_sdiff_of_subset hqr,
        (mem_level.mp hx).2, (mem_level.mp hR).2, (mem_level.mp hq).2]
    exact congrArg (k + ·) (Nat.add_sub_cancel_left (k + 1) 1)
  · intro h
    have hqx := sibling_inter (R := R) hxq
    rw [h, inter_self] at hqx
    have hcard := congrArg Finset.card hqx
    rw [(mem_level.mp hq).2, (mem_level.mp hx).2] at hcard
    exact Nat.succ_ne_self k hcard

/-- Fixing the lower end of a flag injects all upper faces over `q` into
the neighbors of `X` other than `q`. -/
theorem deg_sibling (hK : Closed K) (hx : X ∈ level K k)
    (hq : q ∈ level K (k + 1)) (hxq : X ⊆ q) :
    deg K (k + 1) q + 1 ≤ deg K k X := by
  have hqX : q ∈ nbr K k {X} := mem_nbr.mpr ⟨hq, X, mem_singleton_self X, hxq⟩
  have hsub : ∀ R ∈ nbr K (k + 1) {q}, q ⊆ R := by
    intro R hR
    simpa only [mem_singleton, exists_eq_left] using (mem_nbr.mp hR).2
  unfold deg
  rw [← card_erase_add_one hqX]
  apply Nat.add_le_add_right
  refine card_le_card_of_injOn (sibling X q) ?_ ?_
  · intro R hR
    obtain ⟨hs, hn, _⟩ := sibling_info hK hx hq (mem_nbr.mp hR).1 hxq (hsub R hR)
    exact mem_erase.mpr ⟨hn, mem_nbr.mpr ⟨hs, X, mem_singleton_self X, subset_union_left⟩⟩
  · intro R hR S hS h
    exact (sibling_union hxq (hsub R hR)).symm.trans
      ((congrArg (fun z => q ∪ z) h).trans (sibling_union hxq (hsub S hS)))

/-- A face on level `k + 1` has at most `k + 1` lower neighbors in `E`. -/
theorem below_card (hE : E ⊆ level K k) (hq : q ∈ level K (k + 1)) :
    (E.filter (fun x => x ⊆ q)).card ≤ k + 1 := by
  calc
    _ ≤ (q.powersetCard k).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hxE, hxq⟩ := mem_filter.mp hx
      exact mem_powersetCard.mpr ⟨hxq, (mem_level.mp (hE hxE)).2⟩
    _ = k + 1 := by rw [card_powersetCard, (mem_level.mp hq).2, Nat.choose_succ_self_right]

/-- Fixing the upper end of a flag gives distinct siblings for the lower
faces. Their weights and the weight of `q` fit in the full sum below `R`. -/
theorem sibling_sum (hK : Closed K) (hE : E ⊆ level K k) (hq : q ∈ nbr K k E)
    (hR : R ∈ level K (k + 2)) (hqr : q ⊆ R) (w f : Finset α → ℝ)
    (hw : ∀ z ∈ nbr K k E, 0 ≤ w z)
    (hf : ∀ x ∈ E, ∀ z ∈ nbr K k E, x ⊆ z → f x ≤ w z) :
    (∑ x ∈ E.filter (fun x => x ⊆ q), f x) + w q ≤
      ∑ z ∈ (nbr K k E).filter (fun z => z ⊆ R), w z := by
  let A := E.filter (fun x => x ⊆ q)
  let B := (nbr K k E).filter (fun z => z ⊆ R)
  let g := fun x => sibling x q R
  have hqB : q ∈ B := mem_filter.mpr ⟨hq, hqr⟩
  have hg : ∀ x ∈ A, g x ∈ B.erase q := by
    intro x hx
    obtain ⟨hxE, hxq⟩ := mem_filter.mp hx
    obtain ⟨hs, hn, hsR⟩ := sibling_info hK (hE hxE) (mem_nbr.mp hq).1 hR hxq hqr
    exact mem_erase.mpr ⟨hn, mem_filter.mpr
      ⟨mem_nbr.mpr ⟨hs, x, hxE, subset_union_left⟩, hsR⟩⟩
  have hinj : Set.InjOn g A := by
    intro x hx y hy h
    exact (sibling_inter (R := R) (mem_filter.mp hx).2).symm.trans
      ((congrArg (fun z => z ∩ q) h).trans (sibling_inter (mem_filter.mp hy).2))
  rw [← sum_erase_add B w hqB]
  apply add_le_add_right
  calc
    ∑ x ∈ A, f x ≤ ∑ x ∈ A, w (g x) := by
      refine sum_le_sum fun x hx => hf x (mem_filter.mp hx).1 (g x) ?_ subset_union_left
      exact (mem_filter.mp (mem_erase.mp (hg x hx)).2).1
    _ = ∑ z ∈ A.image g, w z := (sum_image hinj).symm
    _ ≤ ∑ z ∈ B.erase q, w z := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact image_subset_iff.mpr hg
      · exact fun z hz _ => hw z (mem_filter.mp (mem_erase.mp hz).2).1

end U265
