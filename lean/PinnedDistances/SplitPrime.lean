import Mathlib
import PinnedDistances.WeightedPin

open Finset

namespace PinnedDistances

variable {p : ℕ} [Fact p.Prime]

def lin (c : ZMod p) (v : ℤ × ℤ) : ZMod p := (v.1 : ZMod p) + c * (v.2 : ZMod p)

lemma exists_sqrt_neg_one (hp : p % 4 ≠ 3) : ∃ c : ZMod p, c ^ 2 = -1 := by
  obtain ⟨c, hc⟩ := ZMod.exists_sq_eq_neg_one_iff.2 hp
  exact ⟨c, by rw [sq, ← hc]⟩

lemma split_prime (c : ZMod p) (hc : c ^ 2 = -1) (x y : ℤ × ℤ)
    (h : (p : ℤ) ∣ nsq (x - y)) : lin c x = lin c y ∨ lin (-c) x = lin (-c) y := by
  have h0 : ((nsq (x - y) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  have hfac : ((nsq (x - y) : ℤ) : ZMod p) =
      (lin c x - lin c y) * (lin (-c) x - lin (-c) y) := by
    unfold nsq lin
    simp only [Prod.fst_sub, Prod.snd_sub]
    push_cast
    linear_combination ((x.2 : ZMod p) - (y.2 : ZMod p)) ^ 2 * hc
  rw [hfac] at h0
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact Or.inl (sub_eq_zero.1 h1)
  · exact Or.inr (sub_eq_zero.1 h1)

lemma card_pairs_eq_le' {β : Type*} [DecidableEq β] (A : Finset (ℤ × ℤ)) (f : ℤ × ℤ → β)
    (M : ℕ) (hM : ∀ x ∈ A, #(A.filter (fun y => f y = f x)) ≤ M) :
    #((A ×ˢ A).filter (fun q => f q.1 = f q.2)) ≤ #A * M := by
  rw [card_filter, sum_product]
  calc ∑ x ∈ A, ∑ y ∈ A, (if f (x, y).1 = f (x, y).2 then 1 else 0)
      = ∑ x ∈ A, #(A.filter (fun y => f y = f x)) := by
        refine sum_congr rfl fun x _ => ?_
        rw [card_filter]
        refine sum_congr rfl fun y _ => ?_
        rcases eq_or_ne (f x) (f y) with h | h
        · simp [h]
        · simp [h, h.symm]
    _ ≤ ∑ _x ∈ A, M := sum_le_sum hM
    _ = #A * M := by simp

theorem split_prime_increment (hp : p % 4 ≠ 3) (A : Finset (ℤ × ℤ)) (hA : A.Nonempty) :
    ∃ c : ZMod p, c ^ 2 = -1 ∧ ∃ x₀ ∈ A, ∃ x₁ ∈ A,
      #A * #A ≤ #((A ×ˢ A).filter (fun q => ¬ (p : ℤ) ∣ nsq (q.1 - q.2)))
        + #A * #(A.filter (fun y => lin c y = lin c x₀))
        + #A * #(A.filter (fun y => lin (-c) y = lin (-c) x₁)) := by
  obtain ⟨c, hc⟩ := exists_sqrt_neg_one (p := p) hp
  refine ⟨c, hc, ?_⟩
  obtain ⟨x₀, hx₀, h₀⟩ := A.exists_max_image (fun x => #(A.filter (fun y => lin c y = lin c x))) hA
  obtain ⟨x₁, hx₁, h₁⟩ :=
    A.exists_max_image (fun x => #(A.filter (fun y => lin (-c) y = lin (-c) x))) hA
  refine ⟨x₀, hx₀, x₁, hx₁, ?_⟩
  have hsplit := card_filter_add_card_filter_not (s := A ×ˢ A)
    (fun q : (ℤ × ℤ) × (ℤ × ℤ) => ¬ (p : ℤ) ∣ nsq (q.1 - q.2))
  have hbad : #((A ×ˢ A).filter (fun q => ¬ ¬ (p : ℤ) ∣ nsq (q.1 - q.2))) ≤
      #((A ×ˢ A).filter (fun q => lin c q.1 = lin c q.2)) +
        #((A ×ˢ A).filter (fun q => lin (-c) q.1 = lin (-c) q.2)) := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro q hq
    rw [mem_filter, not_not] at hq
    rcases split_prime c hc q.1 q.2 hq.2 with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hq.1, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hq.1, h⟩)
  have hu := card_pairs_eq_le' A (lin c) _ h₀
  have hv := card_pairs_eq_le' A (lin (-c)) _ h₁
  rw [card_product] at hsplit
  linarith

end PinnedDistances
