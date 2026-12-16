import U265.Conclusion

/-!
# Independent statement checks

Type-check these reformulations against the exported results. The proof of
each statement may invoke the project, while the first five statements
use only ordinary mathematical notions from Lean and mathlib.
-/

namespace U265StatementAudit

/-- Finite ground set, with the generated ideal and the antichain condition stated elementwise. -/
theorem journalProbe (n r t : ℕ) (hr : 1 ≤ r)
    (T K : Finset (Finset (Fin n))) (ht : T.card = t)
    (hu : ∀ x ∈ T, x.card = r)
    (hK : ∀ x, x ∈ K ↔ ∃ y ∈ T, x ⊆ y)
    (hw : ∀ A ⊆ K, (∀ x ∈ A, ∀ y ∈ A, x ⊆ y → x = y) → A.card ≤ t) :
    (K.card : ℝ) ≤ ((2 : ℝ) ^ (2 * (r - 1)) - 1) * t / (Nat.choose (2*r-1) r : ℝ) + t + 1 := by
  have hEq : K = T.biUnion (fun x => x.powerset) := by
    ext x
    simp only [hK x, Finset.mem_biUnion, Finset.mem_powerset]
  subst K
  have h := U265.dhl_conjecture12 n r t hr T ht hu
    (fun A hA hanti => hw A hA (fun _ hx _ hy hxy => hanti.eq hx hy hxy))
  rw [show 2 * (r - 1) = 2 * r - 2 by omega]
  refine h.trans_eq ?_
  ring

/-- An arbitrary ground type needs no decidable-equality hypothesis in the external statement. -/
theorem generalProbe {X : Type*} (r : ℕ) (hr : 1 ≤ r)
    (T K : Finset (Finset X)) (hu : ∀ x ∈ T, x.card = r)
    (hK : ∀ x, x ∈ K ↔ ∃ y ∈ T, x ⊆ y)
    (hw : ∀ A ⊆ K, (∀ x ∈ A, ∀ y ∈ A, x ⊆ y → x = y) → A.card ≤ T.card) :
    (K.card : ℝ) ≤ (1 + ((2 : ℝ) ^ (2 * r - 2) - 1) / Nat.choose (2*r-1) r) * T.card + 1 := by
  classical
  have hEq : K = U265.down T := by
    ext x
    rw [hK, U265.mem_down]
  subst K
  exact U265.conjecture12 T r hr hu (fun A hA hanti =>
    hw A hA (fun _ hx _ hy hxy => hanti.eq hx hy hxy))

/-- Check both directions of the antichain interpretation. -/
theorem antichainProbe {X : Type*} (A : Finset (Finset X)) :
    IsAntichain (· ⊆ ·) (↑A : Set (Finset X)) ↔
      (∀ x ∈ A, ∀ y ∈ A, x ⊆ y → x = y) :=
  ⟨fun h _ hx _ hy hxy => h.eq hx hy hxy, fun h _ hx _ hy hne hxy => hne (h _ hx _ hy hxy)⟩

/-- A strictly smaller coefficient fails, expressed without any project-specific predicates. -/
theorem sharpProbe (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) (c : ℝ)
    (hc : c < ((2 : ℝ) ^ (2*r-2) - 1) / Nat.choose (2*r-1) r + 1) :
    ∃ T : Finset (Finset (Fin b × Fin (2*r-1))),
      (∀ x ∈ T, x.card = r) ∧
      (∀ A ⊆ T.biUnion (fun x => x.powerset),
        (∀ x ∈ A, ∀ y ∈ A, x ⊆ y → x = y) → A.card ≤ T.card) ∧
      T.card = b * Nat.choose (2*r-1) r ∧
      c * T.card + 1 < ((T.biUnion (fun x => x.powerset)).card : ℝ) := by
  rw [add_comm (_ / _) 1] at hc
  obtain ⟨T,hu,hh,ht,hl⟩ := U265.optimal r b hr hb c hc
  exact ⟨T,hu,fun A hA hanti => hh A hA ((antichainProbe A).mpr hanti),ht,hl⟩

/-- Write both neighborhoods as filters on K and replace positive degree by an actual extension. -/
theorem transferProbe {X : Type*} [DecidableEq X]
    (K : Finset (Finset X)) (k : ℕ) (a : ℝ) (ha : 0 < a)
    (hK : ∀ x ∈ K, ∀ y : Finset X, y ⊆ x → y ∈ K)
    (hpos : ∀ x ∈ K, x.card = k → ∃ q ∈ K, q.card = k + 1 ∧ x ⊆ q)
    (hex : ∀ S : Finset (Finset X), (∀ x ∈ S, x ∈ K ∧ x.card = k+1) →
      a * S.card ≤ ((K.filter (fun R => R.card = k+2 ∧ ∃ q ∈ S, q ⊆ R)).card : ℝ))
    (E : Finset (Finset X)) (hE : ∀ x ∈ E, x ∈ K ∧ x.card = k) :
    (1 + ((k : ℝ) + 2) * a) * E.card ≤
      (k + 1 : ℝ) * ((K.filter (fun q => q.card = k+1 ∧ ∃ x ∈ E, x ⊆ q)).card : ℝ) := by
  have hN (S : Finset (Finset X)) (i : ℕ) :
      U265.nbr K i S = K.filter (fun q => q.card = i+1 ∧ ∃ x ∈ S, x ⊆ q) := by
    ext q
    simp only [U265.mem_nbr, U265.mem_level, Finset.mem_filter, and_assoc]
  rw [← hN E k]
  refine U265.hall_transfer K k a ha (fun {_ y} hy hxy => hK y hy _ hxy) ?_ ?_ E
      (fun x hx => U265.mem_level.mpr (hE x hx))
  · intro x hx
    obtain ⟨hxK, hxc⟩ := U265.mem_level.mp hx
    obtain ⟨q,hq,hc,hxq⟩ := hpos x hxK hxc
    exact Finset.card_pos.mpr ⟨q,U265.mem_nbr.mpr
      ⟨U265.mem_level.mpr ⟨hq,hc⟩, x, Finset.mem_singleton_self x, hxq⟩⟩
  · intro S hS
    rw [hN S (k+1)]
    exact hex S (fun _ hx => U265.mem_level.mp (hS hx))

/-- The parameter t can be zero on any ground set, including the empty ground set. -/
theorem emptyProbe (n r : ℕ) (hr : 0 < r) :
    let T : Finset (Finset (Fin n)) := ∅
    ((T.biUnion (fun x => x.powerset)).card : ℝ) ≤
      (((2 : ℝ)^(2*r-2) - 1) / Nat.choose (2*r-1) r + 1) * (0 : ℕ) + 1 := by
  dsimp only
  exact U265.dhl_conjecture12 n r 0 hr ∅ rfl (by simp) (by simp)

/-- At rank one the formula specializes to the expected unit coefficient. -/
theorem oneRankProbe {X : Type*} [DecidableEq X] (T : Finset (Finset X))
    (hu : U265.Uniform T 1) (hh : U265.Heavy T) :
    ((U265.down T).card : ℝ) ≤ T.card + 1 := by
  simpa using U265.conjecture12 T 1 Nat.zero_lt_one hu hh

#print axioms journalProbe
#print axioms generalProbe
#print axioms antichainProbe
#print axioms sharpProbe
#print axioms transferProbe
#print axioms emptyProbe
#print axioms oneRankProbe

end U265StatementAudit
