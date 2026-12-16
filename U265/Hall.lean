import U265.Basic

/-! The Hall inequality at the top two levels and purity below the top. -/

namespace U265

variable {α : Type*} [DecidableEq α]

/-- Replacing the top neighbors of `S` by `S` gives an antichain in the downset. -/
theorem hall_base (T : Finset (Finset α)) (k : ℕ) (hu : Uniform T (k + 1))
    (hh : Heavy T) (S : Finset (Finset α)) (hS : S ⊆ level (down T) k) :
    S.card ≤ (nbr (down T) k S).card := by
  let N := nbr (down T) k S
  have top (q : Finset α) : q ∈ level (down T) (k + 1) ↔ q ∈ T := by
    rw [level_top T (k + 1) hu]
  have hNT : N ⊆ T := fun q hq => (top q).mp (mem_nbr.mp hq).1
  have cardS {x : Finset α} (hx : x ∈ S) : x.card = k := (mem_level.mp (hS hx)).2
  have hdisj : Disjoint S (T \ N) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    exact (Nat.ne_of_lt (Nat.lt_succ_self k))
      ((cardS hx).symm.trans (hu x (Finset.mem_sdiff.mp hx').1))
  have hsub : S ∪ (T \ N) ⊆ down T := by
    intro x hx
    rcases Finset.mem_union.mp hx with hs | ht
    · exact (mem_level.mp (hS hs)).1
    · exact (mem_level.mp ((top x).mpr (Finset.mem_sdiff.mp ht).1)).1
  have hanti : IsAntichain (· ⊆ ·) (↑(S ∪ (T \ N)) : Set (Finset α)) := by
    intro x hx y hy hne hxy
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hxy, hne⟩)
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff] at hx hy
    rcases hx with hx | ⟨hx, -⟩ <;> rcases hy with hy | ⟨hy, hny⟩
    · exact (lt_irrefl k) (by simpa only [cardS hx, cardS hy] using hlt)
    · exact hny (mem_nbr.mpr ⟨(top y).mpr hy, x, hx, hxy⟩)
    · exact (Nat.not_lt_of_ge (Nat.le_succ k)) (by simpa only [hu x hx, cardS hy] using hlt)
    · exact (lt_irrefl (k + 1)) (by simpa only [hu x hx, hu y hy] using hlt)
  have hc := hh _ hsub hanti
  rw [Finset.card_union_of_disjoint hdisj, Nat.add_comm] at hc
  exact Nat.le_of_add_le_add_left (hc.trans_eq (Finset.card_sdiff_add_card_eq_card hNT).symm)

/-- A face below rank `r` extends by one element inside a top set witnessing its membership. -/
theorem deg_pos (T : Finset (Finset α)) {k r : ℕ} (hu : Uniform T r) (hk : k < r)
    (x : Finset α) (hx : x ∈ level (down T) k) : 0 < deg (down T) k x := by
  obtain ⟨hxK, hcard⟩ := mem_level.mp hx
  obtain ⟨t, ht, hxt⟩ := mem_down.mp hxK
  obtain ⟨q, hxq, hqt, hq⟩ := Finset.exists_subsuperset_card_eq hxt
    (show x.card ≤ k + 1 by rw [hcard]; exact Nat.le_succ k)
    (show k + 1 ≤ t.card by rw [hu t ht]; exact hk)
  exact Finset.card_pos.mpr ⟨q, mem_nbr.mpr
    ⟨mem_level.mpr ⟨mem_down.mpr ⟨t, ht, hqt⟩, hq⟩, x, Finset.mem_singleton_self x, hxq⟩⟩

end U265
