import U265.Scalar
import U265.Incidence
import U265.Sibling
import U265.Weighted

/-!
# Local transfer of upper-neighborhood expansion

The weighted lemma allows a signed left side. Using the score a*g + s*w
directly gives the same edge bound as taking its positive part, because
the majorant on the upper side is nonnegative.
-/

namespace U265
open Finset
variable {α : Type*} [DecidableEq α]

/-- Select a lower face of minimum degree at every active intermediate face. -/
private theorem minimizers (K E : Finset (Finset α)) (k : ℕ) :
    ∃ p : Finset α → Finset α, ∀ q, q ∈ nbr K k E →
      p q ∈ E ∧ p q ⊆ q ∧ ∀ x ∈ E, x ⊆ q → deg K k (p q) ≤ deg K k x := by
  refine Classical.axiomOfChoice
    (β := fun _ : Finset α => Finset α)
    (r := fun q y => q ∈ nbr K k E → y ∈ E ∧ y ⊆ q ∧
      ∀ x ∈ E, x ⊆ q → deg K k y ≤ deg K k x) ?_
  intro q
  by_cases hq : q ∈ nbr K k E
  · obtain ⟨x, hx, hxq⟩ := (mem_nbr.mp hq).2
    obtain ⟨y, hy, hmin⟩ := exists_min_image (E.filter (fun u => u ⊆ q))
      (deg K k) ⟨x, mem_filter.mpr ⟨hx, hxq⟩⟩
    exact ⟨y, fun _ => ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2,
      fun z hz hzq => hmin z (mem_filter.mpr ⟨hz, hzq⟩)⟩⟩
  · exact ⟨∅, fun h => (hq h).elim⟩

/-- Construct nonnegative intermediate weights satisfying the edge inequality. -/
theorem transfer_weights {K E : Finset (Finset α)} {k : ℕ} {a D : ℝ}
    (hK : Closed K) (hE : E ⊆ level K k) (hpos : ∀ x ∈ E, 0 < deg K k x)
    (ha : 0 < a) (hd : D = 1 + ((k : ℝ) + 2) * a) :
    ∃ w : Finset α → ℝ, (∀ q ∈ nbr K k E, 0 ≤ w q) ∧
      ∀ q ∈ nbr K k E, ∀ R ∈ level K (k+2), q ⊆ R →
        a * ((∑ x ∈ E.filter (fun x => x ⊆ q), D / deg K k x) - (k + 1 : ℝ)) +
          (deg K (k+1) q : ℝ) * w q ≤
            a * ∑ z ∈ (nbr K k E).filter (fun z => z ⊆ R), w z := by
  have hD : 0 < D := by rw [hd]; positivity
  let c := (1 + a) / D
  have hc : 0 ≤ c := by unfold c; positivity
  obtain ⟨p,hp⟩ := minimizers K E k
  let w := fun q => max 0 (D / (deg K k (p q) : ℝ) - c)
  have hw : ∀ q ∈ nbr K k E, 0 ≤ w q := fun _ _ => le_max_left _ _
  refine ⟨w, hw, ?_⟩
  intro q hq R hR hqr
  have hq' := (mem_nbr.mp hq).1
  obtain ⟨hpE,hpq,_⟩ := hp q hq
  have hdeg := deg_sibling hK (hE hpE) hq' hpq
  have hsc : ((deg K (k+1) q : ℝ) - a) * w q ≤ a * (k + 1 : ℝ) * (1 - c) := by
    exact scalar_bound ha (by positivity) (Nat.cast_pos.mpr (hpos _ hpE))
      (by rw [hd]; ring) (by exact_mod_cast hdeg)
  have hf : ∀ x ∈ E, ∀ z ∈ nbr K k E, x ⊆ z → D / (deg K k x : ℝ) - c ≤ w z := by
    intro x hx z hz hxz
    have hpz := hp z hz
    apply le_trans _ (le_max_right _ _)
    exact sub_le_sub (div_le_div_of_nonneg_left hD.le
      (Nat.cast_pos.mpr (hpos _ hpz.1)) (Nat.cast_le.mpr (hpz.2.2 x hx hxz))) le_rfl
  have hsib := sibling_sum hK hE hq hR hqr w (fun x => D / deg K k x - c) hw hf
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hsib
  exact edge_bound ha hc (by exact_mod_cast below_card hE hq') hsib hsc

/-- Weighted expansion and double counting cancel the terms s(q) w(q). -/
theorem transfer_cancel {K Q : Finset (Finset α)} {k : ℕ} {a : ℝ}
    (ha : 0 < a) (hQ : Q ⊆ level K (k+1))
    (hex : ∀ S ⊆ level K (k+1), a * (S.card : ℝ) ≤ (nbr K (k+1) S).card)
    (g w : Finset α → ℝ) (hw : ∀ q ∈ Q, 0 ≤ w q)
    (hedge : ∀ q ∈ Q, ∀ R ∈ level K (k+2), q ⊆ R →
      a * g q + (deg K (k+1) q : ℝ) * w q ≤
        a * ∑ z ∈ Q.filter (fun z => z ⊆ R), w z) :
    ∑ q ∈ Q, g q ≤ 0 := by
  have h := weighted Q (level K (k+2)) (fun q R => q ⊆ R) a ha
    (fun q => a * g q + (deg K (k+1) q : ℝ) * w q)
    (fun R => a * ∑ z ∈ Q.filter (fun z => z ⊆ R), w z)
    (fun S hS => hex S (hS.trans hQ))
    (fun _ _ => mul_nonneg ha.le (sum_nonneg fun z hz => hw z (mem_filter.mp hz).1))
    hedge
  rw [← mul_sum, upper_sum K Q k w] at h
  have h' := le_of_mul_le_mul_left h ha
  rw [sum_add_distrib, ← mul_sum] at h'
  exact le_of_mul_le_mul_left (by rw [mul_zero]; exact add_le_iff_nonpos_left.mp h') ha

/-- Transfer on three successive ranks of a finite downset, all real a > 0.
Only the lower faces actually used by E need a nonzero upper degree. -/
theorem hall_transfer_local (K : Finset (Finset α)) (k : ℕ) (a : ℝ) (ha : 0 < a)
    (hK : Closed K)
    (hex : ∀ S ⊆ level K (k+1), a * (S.card : ℝ) ≤ (nbr K (k+1) S).card)
    (E : Finset (Finset α)) (hE : E ⊆ level K k) (hpos : ∀ x ∈ E, 0 < deg K k x) :
    (1 + ((k : ℝ) + 2) * a) * E.card ≤ (k + 1 : ℝ) * (nbr K k E).card := by
  let D := 1 + ((k : ℝ) + 2) * a
  obtain ⟨w,hw,hedge⟩ := transfer_weights hK hE hpos ha (show D = _ from rfl)
  have hQ : nbr K k E ⊆ level K (k+1) := fun _ h => (mem_nbr.mp h).1
  have h := transfer_cancel ha hQ hex
    (fun q => (∑ x ∈ E.filter (fun x => x ⊆ q), D / deg K k x) - (k + 1 : ℝ))
    w hw hedge
  rw [sum_sub_distrib, charge_sum K E k D hpos, sum_const, nsmul_eq_mul, mul_comm _ (k + 1 : ℝ)] at h
  exact sub_nonpos.mp h

/-- Formula (4) of the private paper, with the lower extension hypothesis on the full rank. -/
theorem hall_transfer (K : Finset (Finset α)) (k : ℕ) (a : ℝ) (ha : 0 < a)
    (hK : Closed K) (hpos : ∀ x ∈ level K k, 0 < deg K k x)
    (hex : ∀ S ⊆ level K (k+1), a * (S.card : ℝ) ≤ (nbr K (k+1) S).card)
    (E : Finset (Finset α)) (hE : E ⊆ level K k) :
    (1 + ((k : ℝ) + 2) * a) * E.card ≤ (k + 1 : ℝ) * (nbr K k E).card :=
  hall_transfer_local K k a ha hK hex E hE (fun x hx => hpos x (hE hx))

end U265
