import U265.Conclusion

/-! A single complete block attains the subfamily coefficient at every rank, including zero. -/
namespace U265
open Finset

theorem full_neighborhood {α : Type*} [DecidableEq α] (K : Finset (Finset α))
    (hK : Closed K) (i : ℕ) : nbr K i (level K i) = level K (i+1) := by
  apply Finset.Subset.antisymm (filter_subset _ _)
  intro q hq
  obtain ⟨hqK,hc⟩ := mem_level.mp hq
  obtain ⟨x,hxq,hx⟩ := exists_subset_card_eq (show i ≤ q.card by omega)
  exact mem_nbr.mpr ⟨hq, x, mem_level.mpr ⟨hK hqK hxq, hx⟩, hxq⟩

theorem Blocks.single_size (n i : ℕ) : (Blocks.family 1 n i).card = n.choose i := by
  cases i with
  | zero => rw [Blocks.family_zero (by omega), card_singleton, Nat.choose_zero_right]
  | succ i => rw [Blocks.card_family (Nat.succ_pos i), one_mul]

/-- The same heavy family witnesses every expansion coefficient.
Nonemptiness of the tested level rules out vacuous equality. -/
theorem neighborhood_sharp (r : ℕ) (hr : 0 < r) :
    ∃ T : Finset (Finset (Fin 1 × Fin (2*r-1))), Uniform T r ∧ Heavy T ∧
      ∀ i < r, ∃ E ⊆ level (down T) i, E.Nonempty ∧
        ((2*r-1-i : ℕ) : ℝ) / (i+1 : ℝ) * E.card = (nbr (down T) i E).card := by
  let n := 2*r-1
  let T := Blocks.family 1 n r
  have hnr : r ≤ n := by dsimp [n]; omega
  have hcard : ∀ i ≤ r, (level (down T) i).card = n.choose i := by
    intro i hi
    rw [Blocks.level_down_family hnr hi, Blocks.single_size]
  refine ⟨T, Blocks.uniform _ _ _, Blocks.heavy r 1 hr, ?_⟩
  intro i hi
  refine ⟨level (down T) i, Finset.Subset.refl _, ?_, ?_⟩
  · rw [← card_pos, hcard i hi.le]
    exact Nat.choose_pos (hi.le.trans hnr)
  · rw [full_neighborhood _ (closed_down T), hcard i hi.le, hcard (i+1) hi,
      div_mul_eq_mul_div, div_eq_iff (by positivity : (i+1 : ℝ) ≠ 0), mul_comm _ (n.choose i : ℝ)]
    exact_mod_cast (Nat.choose_succ_right_eq n i).symm

end U265
