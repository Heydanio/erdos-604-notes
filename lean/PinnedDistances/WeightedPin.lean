import Mathlib

open Finset

namespace PinnedDistances

def nsq (v : ℤ × ℤ) : ℤ := v.1 ^ 2 + v.2 ^ 2

def repSet (m : ℤ) : Finset (ℤ × ℤ) :=
  (Icc (-m) m ×ˢ Icc (-m) m).filter (fun v => nsq v = m)

def r2 (m : ℤ) : ℕ := #(repSet m)

lemma mem_repSet {v : ℤ × ℤ} : v ∈ repSet (nsq v) := by
  have h1 := Int.le_self_sq v.1
  have h2 := Int.le_self_sq (-v.1)
  have h3 := Int.le_self_sq v.2
  have h4 := Int.le_self_sq (-v.2)
  have s1 := sq_nonneg v.1
  have s2 := sq_nonneg v.2
  simp only [neg_sq] at h2 h4
  unfold repSet
  rw [mem_filter, mem_product, mem_Icc, mem_Icc]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩ <;> unfold nsq <;> linarith

theorem pin_ge_weighted (A : Finset (ℤ × ℤ)) (x : ℤ × ℤ) :
    ∑ y ∈ A.erase x, (1 : ℚ) / (r2 (nsq (y - x)) : ℚ) ≤
      (#((A.erase x).image (fun y => nsq (y - x))) : ℚ) := by
  set s := A.erase x
  set T := s.image (fun y => nsq (y - x))
  rw [← sum_fiberwise_of_maps_to (g := fun y => nsq (y - x)) (t := T)
    (fun y hy => mem_image_of_mem _ hy)]
  have hT : (#T : ℚ) = ∑ _m ∈ T, (1 : ℚ) := by simp
  rw [hT]
  refine sum_le_sum fun m hm => ?_
  have hfib : ∑ y ∈ s with nsq (y - x) = m, (1 : ℚ) / (r2 (nsq (y - x)) : ℚ) =
      (#{y ∈ s | nsq (y - x) = m} : ℚ) * (1 / (r2 m : ℚ)) := by
    rw [sum_congr rfl (g := fun _ => (1 : ℚ) / (r2 m : ℚ)), sum_const, nsmul_eq_mul]
    intro y hy
    rw [(mem_filter.1 hy).2]
  rw [hfib]
  have hcard : #{y ∈ s | nsq (y - x) = m} ≤ r2 m := by
    refine card_le_card_of_injOn (fun y => y - x) (fun y hy => ?_) ?_
    · have h := (mem_filter.1 hy).2
      simpa [h] using (mem_repSet (v := y - x))
    · intro y _ z _ hyz
      simpa using hyz
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hm
  have hpos : 0 < #{z ∈ s | nsq (z - x) = nsq (y - x)} :=
    card_pos.2 ⟨y, mem_filter.2 ⟨hy, rfl⟩⟩
  have hr : (0 : ℚ) < r2 (nsq (y - x)) := by exact_mod_cast lt_of_lt_of_le hpos hcard
  rw [mul_one_div, div_le_one hr]
  exact_mod_cast hcard

end PinnedDistances
