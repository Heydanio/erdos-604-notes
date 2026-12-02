import Mathlib
import PinnedDistances.GeneralZoom

open Finset

namespace PinnedDistances

lemma gmul_sub (a₀ b₀ : ℤ) (r q : ℤ × ℤ) : gmul a₀ b₀ r - gmul a₀ b₀ q = gmul a₀ b₀ (r - q) := by
  unfold gmul; ext <;> simp <;> ring

lemma gmul_comp (a b c e : ℤ) (r : ℤ × ℤ) :
    gmul a b (gmul c e r) = gmul (a * c - b * e) (a * e + b * c) r := by
  unfold gmul; ext <;> simp <;> ring

lemma nsq_eq_zero {v : ℤ × ℤ} (h : nsq v = 0) : v = 0 := by
  unfold nsq at h
  have h1 : v.1 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have h2 : v.2 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  exact Prod.ext (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1)
    (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2)

lemma gmul_injective (a₀ b₀ : ℤ) (hab : a₀ ^ 2 + b₀ ^ 2 ≠ 0) :
    Function.Injective (gmul a₀ b₀) := by
  intro r q h
  have h0 : nsq (gmul a₀ b₀ (r - q)) = 0 := by
    rw [← gmul_sub, h, sub_self]; rfl
  rw [nsq_gmul] at h0
  have : nsq (r - q) = 0 := (mul_eq_zero.1 h0).resolve_left hab
  exact sub_eq_zero.1 (nsq_eq_zero this)

theorem zoom_pins (p : ℕ) (hp : 0 < p) (a₀ b₀ : ℤ) (hab : a₀ ^ 2 + b₀ ^ 2 = p)
    (x₀ : ℤ × ℤ) (B : Finset (ℤ × ℤ)) (q : ℤ × ℤ) :
    #((((B.image (fun r => x₀ + gmul a₀ b₀ r)).erase (x₀ + gmul a₀ b₀ q)).image
        (fun y => nsq (y - (x₀ + gmul a₀ b₀ q))))) =
      #((B.erase q).image (fun r => nsq (r - q))) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hinj : Function.Injective (fun r => x₀ + gmul a₀ b₀ r) := fun r s h =>
    gmul_injective a₀ b₀ (by rw [hab]; exact hp0) (add_left_cancel h)
  rw [← image_erase hinj, image_image]
  have e : (fun y => nsq (y - (x₀ + gmul a₀ b₀ q))) ∘ (fun r => x₀ + gmul a₀ b₀ r) =
      (fun m => (p : ℤ) * m) ∘ (fun r => nsq (r - q)) := by
    funext r
    simp only [Function.comp, add_sub_add_left_eq_sub, gmul_sub, nsq_gmul, hab]
  rw [e, ← image_image, card_image_of_injective _ (mul_right_injective₀ hp0)]

def boxIdx (s : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (v.1 / s, v.2 / s)

theorem box_pigeonhole (s : ℤ) (B : Finset (ℤ × ℤ)) (hB : B.Nonempty) :
    ∃ c ∈ B.image (boxIdx s),
      #B ≤ #(B.image (boxIdx s)) * #(B.filter (fun v => boxIdx s v = c)) := by
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image (B.image (boxIdx s))
    (fun c => #(B.filter (fun v => boxIdx s v = c))) (hB.image (boxIdx s))
  refine ⟨c, hc, ?_⟩
  rw [card_eq_sum_card_fiberwise (f := boxIdx s) (t := B.image (boxIdx s))
    (fun x hx => mem_image_of_mem _ hx)]
  calc ∑ b ∈ B.image (boxIdx s), #(B.filter (fun v => boxIdx s v = b))
      ≤ ∑ _b ∈ B.image (boxIdx s), #(B.filter (fun v => boxIdx s v = c)) := sum_le_sum hmax
    _ = _ := by simp

end PinnedDistances
