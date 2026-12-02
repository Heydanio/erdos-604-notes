import Mathlib
import PinnedDistances.SplitPrime

namespace PinnedDistances

def gmul (a₀ b₀ : ℤ) (q : ℤ × ℤ) : ℤ × ℤ := (a₀ * q.1 - b₀ * q.2, a₀ * q.2 + b₀ * q.1)

lemma nsq_gmul (a₀ b₀ : ℤ) (q : ℤ × ℤ) : nsq (gmul a₀ b₀ q) = (a₀ ^ 2 + b₀ ^ 2) * nsq q := by
  unfold nsq gmul; ring

theorem zoom_gen (p : ℕ) (hp : p.Prime) (a₀ b₀ : ℤ) (hab : a₀ ^ 2 + b₀ ^ 2 = p)
    (d : ℤ × ℤ) (h : (p : ℤ) ∣ d.1 * b₀ - d.2 * a₀) :
    ∃ q : ℤ × ℤ, d = gmul a₀ b₀ q ∧ nsq d = p * nsq q := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb : ¬ (p : ℤ) ∣ b₀ := by
    intro hb
    have ha2 : (p : ℤ) ∣ a₀ ^ 2 := by
      have : (p : ℤ) ∣ a₀ ^ 2 + b₀ ^ 2 := by rw [hab]
      exact (dvd_add_left (dvd_pow hb two_ne_zero)).1 this
    have ha : (p : ℤ) ∣ a₀ := hpz.dvd_of_dvd_pow ha2
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    have hab' := hab
    rw [hu, hv] at hab'
    have hpp : (p : ℤ) * (p * (u ^ 2 + v ^ 2)) = p * 1 := by linear_combination hab'
    have h1 : (p : ℤ) * (u ^ 2 + v ^ 2) = 1 := mul_left_cancel₀ hp0 hpp
    have hp1 : (p : ℤ) ∣ 1 := ⟨_, h1.symm⟩
    exact hpz.not_dvd_one hp1
  obtain ⟨k, hk⟩ := h
  have h2 : (p : ℤ) ∣ (d.1 * a₀ + d.2 * b₀) * b₀ := ⟨a₀ * k + d.2, by linear_combination a₀ * hk + d.2 * hab⟩
  obtain ⟨k₁, hk₁⟩ := (hpz.dvd_or_dvd h2).resolve_right hb
  refine ⟨(k₁, -k), ?_, ?_⟩
  · have e1 : (p : ℤ) * (a₀ * k₁ - b₀ * (-k)) = p * d.1 := by
      linear_combination (-a₀) * hk₁ + (-b₀) * hk + d.1 * hab
    have e2 : (p : ℤ) * (a₀ * (-k) + b₀ * k₁) = p * d.2 := by
      linear_combination (-b₀) * hk₁ + a₀ * hk + d.2 * hab
    exact Prod.ext (mul_left_cancel₀ hp0 e1).symm (mul_left_cancel₀ hp0 e2).symm
  · have hd : d = gmul a₀ b₀ (k₁, -k) := by
      have e1 : (p : ℤ) * (a₀ * k₁ - b₀ * (-k)) = p * d.1 := by
        linear_combination (-a₀) * hk₁ + (-b₀) * hk + d.1 * hab
      have e2 : (p : ℤ) * (a₀ * (-k) + b₀ * k₁) = p * d.2 := by
        linear_combination (-b₀) * hk₁ + a₀ * hk + d.2 * hab
      exact Prod.ext (mul_left_cancel₀ hp0 e1).symm (mul_left_cancel₀ hp0 e2).symm
    rw [hd, nsq_gmul, hab]

lemma class_dvd {p : ℕ} [Fact p.Prime] (c : ZMod p) (a₀ b₀ : ℤ)
    (hcb : c * (b₀ : ZMod p) = -(a₀ : ZMod p)) (x y : ℤ × ℤ) (h : lin c x = lin c y) :
    (p : ℤ) ∣ (x - y).1 * b₀ - (x - y).2 * a₀ := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have e : (((x - y).1 * b₀ - (x - y).2 * a₀ : ℤ) : ZMod p) =
      (b₀ : ZMod p) * (lin c x - lin c y) := by
    unfold lin
    simp only [Prod.fst_sub, Prod.snd_sub]
    push_cast
    linear_combination (-((x.2 : ZMod p) - (y.2 : ZMod p))) * hcb
  rw [e, h, sub_self, mul_zero]

end PinnedDistances
