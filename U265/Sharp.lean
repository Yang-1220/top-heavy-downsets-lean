import U265.Sum
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Finset.Preimage

/-!
# Attainment by disjoint complete levels

Each block has its own tag in the first coordinate. Every positive level
splits as a disjoint union over these tags. For antichains only a cover is
needed, so the empty set causes no exception in the Sperner argument.
-/

open Finset

namespace U265
namespace Blocks

variable {b n k i : ℕ}

/-- Embed one copy of the ground set in the tagged product. -/
def tag (n : ℕ) (j : Fin b) : Fin n ↪ Fin b × Fin n where
  toFun a := (j, a)
  inj' := fun _ _ h => congrArg Prod.snd h

def support (n : ℕ) (j : Fin b) : Finset (Fin b × Fin n) :=
  univ.map (tag n j)

theorem card_support (j : Fin b) : (support n j).card = n := by
  simp [support]

private theorem index_of_mem {j : Fin b} {a : Fin b × Fin n}
    (ha : a ∈ support n j) : a.1 = j := by
  obtain ⟨x, _, rfl⟩ := mem_map.mp ha
  rfl

/-- All the complete `k`-levels on `b` disjoint supports of size `n`. -/
def family (b n k : ℕ) : Finset (Finset (Fin b × Fin n)) :=
  univ.biUnion fun j : Fin b => (support n j).powersetCard k

theorem mem_family {x : Finset (Fin b × Fin n)} :
    x ∈ family b n k ↔ ∃ j : Fin b, x ⊆ support n j ∧ x.card = k := by
  simp [family]

theorem uniform (b n k : ℕ) : Uniform (family b n k) k := by
  intro x hx
  obtain ⟨_, _, h⟩ := mem_family.mp hx
  exact h

/-- A nonempty face determines its block from any one of its elements. -/
theorem card_family (hk : 0 < k) : (family b n k).card = b * n.choose k := by
  unfold family
  rw [card_biUnion]
  · simp [card_support]
  intro j _ l _ hjl
  refine disjoint_left.mpr ?_
  intro x hxj hxl
  obtain ⟨hsj, hc⟩ := mem_powersetCard.mp hxj
  obtain ⟨a, ha⟩ := card_pos.mp (hk.trans_eq hc.symm)
  exact hjl ((index_of_mem (hsj ha)).symm.trans
    (index_of_mem ((mem_powersetCard.mp hxl).1 ha)))

theorem family_zero (hb : 0 < b) : family b n 0 = {∅} := by
  ext x
  rw [mem_family, mem_singleton]
  constructor
  · rintro ⟨_, _, hx⟩
    exact card_eq_zero.mp hx
  · rintro rfl
    exact ⟨⟨0, hb⟩, empty_subset _, rfl⟩

theorem mem_down_family (hkn : k ≤ n) {x : Finset (Fin b × Fin n)} :
    x ∈ down (family b n k) ↔ ∃ j : Fin b, x ⊆ support n j ∧ x.card ≤ k := by
  simp only [down, mem_biUnion, mem_powerset, mem_family]
  constructor
  · rintro ⟨y, ⟨j, hyj, hcy⟩, hxy⟩
    exact ⟨j, hxy.trans hyj, (card_le_card hxy).trans hcy.le⟩
  · rintro ⟨j, hxj, hcx⟩
    obtain ⟨y, hxy, hyj, hcy⟩ :=
      exists_subsuperset_card_eq hxj hcx (by rw [card_support]; exact hkn)
    exact ⟨y, ⟨j, hyj, hcy⟩, hxy⟩

theorem level_down_family (hkn : k ≤ n) (hi : i ≤ k) :
    level (down (family b n k)) i = family b n i := by
  ext x
  rw [level, mem_filter, mem_down_family hkn, mem_family]
  constructor
  · rintro ⟨⟨j, hxj, _⟩, hx⟩
    exact ⟨j, hxj, hx⟩
  · rintro ⟨j, hxj, hx⟩
    exact ⟨⟨j, hxj, hx.le.trans hi⟩, hx⟩

/-- Cover the antichain by its restrictions to the supports, and apply
Sperner's theorem after removing the tag on each support. -/
theorem heavy (r b : ℕ) (hr : 0 < r) : Heavy (family b (2*r-1) r) := by
  let n := 2*r-1
  have hrn : r ≤ n := by dsimp [n]; omega
  have hchoose : n.choose (n / 2) = n.choose r :=
    Nat.choose_symm_of_eq_add (by dsimp [n]; omega)
  intro A hA hanti
  rw [card_family hr]
  let F (j : Fin b) := (univ : Finset (Fin n)).powerset.filter fun x => x.map (tag n j) ∈ A
  let G (j : Fin b) := (F j).map (mapEmbedding (tag n j)).toEmbedding
  have hcov : A ⊆ univ.biUnion G := by
    intro x hx
    obtain ⟨j, hxj, _⟩ := (mem_down_family hrn).mp (hA hx)
    obtain ⟨y, hy, rfl⟩ := subset_map_iff.mp hxj
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_map.mpr
      ⟨y, mem_filter.mpr ⟨mem_powerset.mpr hy, hx⟩, rfl⟩⟩
  have hbound : ∀ j : Fin b, (G j).card ≤ n.choose r := by
    intro j
    have hF : IsAntichain (· ⊆ ·) (↑(F j) : Set (Finset (Fin n))) := by
      intro x hx y hy hne hxy
      exact hanti (mem_filter.mp hx).2 (mem_filter.mp hy).2
        (fun h => hne (map_inj.mp h)) (map_subset_map.mpr hxy)
    unfold G
    rw [card_map, ← hchoose]
    simpa only [Fintype.card_fin] using hF.sperner
  calc
    _ ≤ (univ.biUnion G).card := card_le_card hcov
    _ ≤ ∑ j : Fin b, (G j).card := card_biUnion_le
    _ ≤ ∑ _j : Fin b, n.choose r := sum_le_sum fun j _ => hbound j
    _ = _ := by simp [n]

theorem card_down (r b : ℕ) (hr : 0 < r) (hb : 0 < b) :
    (down (family b (2*r-1) r)).card =
      1 + b * (2^(2*r-2) - 1 + Nat.choose (2*r-1) r) := by
  have hrn : r ≤ 2*r-1 := by omega
  rw [card_down_eq_sum_levels _ r (uniform _ _ _),
    level_down_family hrn (Nat.zero_le r), family_zero hb, card_singleton,
    ← binom_sum r hr, Finset.mul_sum]
  apply congrArg (1 + ·)
  refine sum_congr rfl ?_
  intro i hi
  rw [level_down_family hrn (mem_Icc.mp hi).2, card_family (mem_Icc.mp hi).1]

/-- Equality in the integer bound on the explicit disjoint-block family. -/
theorem attains (r b : ℕ) (hr : 0 < r) (hb : 0 < b) :
    let T := family b (2*r-1) r
    Nat.choose (2*r-1) r * (down T).card = Nat.choose (2*r-1) r +
      (2^(2*r-2) - 1 + Nat.choose (2*r-1) r) * T.card := by
  dsimp only
  rw [card_down r b hr hb, card_family hr]
  ring

end Blocks

/-- Every positive number of disjoint complete blocks attains the bound. -/
theorem sharp (r b : ℕ) (hr : 0 < r) (hb : 0 < b) :
    ∃ T : Finset (Finset (Fin b × Fin (2*r-1))), Uniform T r ∧ Heavy T ∧
      T.card = b * Nat.choose (2*r-1) r ∧
      (down T).card = 1 + b * (2^(2*r-2) - 1 + Nat.choose (2*r-1) r) :=
  ⟨Blocks.family b (2*r-1) r, Blocks.uniform _ _ _, Blocks.heavy r b hr,
    Blocks.card_family hr, Blocks.card_down r b hr hb⟩

end U265
