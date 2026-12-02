import Mathlib
import PinnedDistances.WeightedPin

open Finset

namespace PinnedDistances

def uCoord (v : ℤ × ℤ) : ℤ := (v.1 + 3 * v.2) % 5

def vCoord (v : ℤ × ℤ) : ℤ := (v.1 + 2 * v.2) % 5

lemma prime_five_int : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)

lemma nsq_factor (d : ℤ × ℤ) :
    nsq d = (d.1 + 3 * d.2) * (d.1 + 2 * d.2) - 5 * (d.1 * d.2 + d.2 ^ 2) := by
  unfold nsq; ring

lemma split5 (x y : ℤ × ℤ) (h : (5 : ℤ) ∣ nsq (x - y)) :
    uCoord x = uCoord y ∨ vCoord x = vCoord y := by
  have h' : (5 : ℤ) ∣ ((x - y).1 + 3 * (x - y).2) * ((x - y).1 + 2 * (x - y).2) := by
    have h5 : (5 : ℤ) ∣ 5 * ((x - y).1 * (x - y).2 + (x - y).2 ^ 2) := dvd_mul_right _ _
    have := dvd_add h h5
    rwa [nsq_factor, sub_add_cancel] at this
  rcases prime_five_int.dvd_or_dvd h' with h1 | h1
  · left
    have e : (x.1 + 3 * x.2) - (y.1 + 3 * y.2) = (x - y).1 + 3 * (x - y).2 := by
      simp only [Prod.fst_sub, Prod.snd_sub]; ring
    exact (Int.modEq_iff_dvd.2 (e ▸ h1)).symm
  · right
    have e : (x.1 + 2 * x.2) - (y.1 + 2 * y.2) = (x - y).1 + 2 * (x - y).2 := by
      simp only [Prod.fst_sub, Prod.snd_sub]; ring
    exact (Int.modEq_iff_dvd.2 (e ▸ h1)).symm

lemma card_pairs_eq_le (A : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ) (M : ℕ)
    (hM : ∀ x ∈ A, #(A.filter (fun y => f y = f x)) ≤ M) :
    #((A ×ˢ A).filter (fun p => f p.1 = f p.2)) ≤ #A * M := by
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

theorem mod5_increment (A : Finset (ℤ × ℤ)) (hA : A.Nonempty) :
    ∃ x₀ ∈ A, ∃ x₁ ∈ A,
      #A * #A ≤ #((A ×ˢ A).filter (fun p => ¬ (5 : ℤ) ∣ nsq (p.1 - p.2)))
        + #A * #(A.filter (fun y => uCoord y = uCoord x₀))
        + #A * #(A.filter (fun y => vCoord y = vCoord x₁)) := by
  obtain ⟨x₀, hx₀, h₀⟩ :=
    A.exists_max_image (fun x => #(A.filter (fun y => uCoord y = uCoord x))) hA
  obtain ⟨x₁, hx₁, h₁⟩ :=
    A.exists_max_image (fun x => #(A.filter (fun y => vCoord y = vCoord x))) hA
  refine ⟨x₀, hx₀, x₁, hx₁, ?_⟩
  have hsplit := card_filter_add_card_filter_not (s := A ×ˢ A)
    (fun p : (ℤ × ℤ) × (ℤ × ℤ) => ¬ (5 : ℤ) ∣ nsq (p.1 - p.2))
  have hbad : #((A ×ˢ A).filter (fun p => ¬ ¬ (5 : ℤ) ∣ nsq (p.1 - p.2))) ≤
      #((A ×ˢ A).filter (fun p => uCoord p.1 = uCoord p.2)) +
        #((A ×ˢ A).filter (fun p => vCoord p.1 = vCoord p.2)) := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro p hp
    rw [mem_filter, not_not] at hp
    rcases split5 p.1 p.2 hp.2 with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hp.1, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hp.1, h⟩)
  have hu := card_pairs_eq_le A uCoord _ h₀
  have hv := card_pairs_eq_le A vCoord _ h₁
  rw [card_product] at hsplit
  linarith

lemma zoom (d : ℤ × ℤ) (h : (5 : ℤ) ∣ d.1 + 3 * d.2) :
    ∃ q : ℤ × ℤ, d = (2 * q.1 - q.2, q.1 + 2 * q.2) ∧ nsq d = 5 * nsq q := by
  obtain ⟨k, hk⟩ := h
  refine ⟨(2 * k - d.2, d.2 - k), Prod.ext ?_ ?_, ?_⟩
  · simp only; linarith
  · simp only; ring
  · have e : d.1 = 5 * k - 3 * d.2 := by linarith
    unfold nsq
    rw [e]
    ring

end PinnedDistances
