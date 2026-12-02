import Mathlib

open Finset

namespace PinnedDistances

abbrev P2 := EuclideanSpace ℝ (Fin 2)

noncomputable def dists (A : Finset P2) (x : P2) : Finset ℝ :=
  (A.erase x).image (fun y => dist y x)

noncomputable def rings (A : Finset P2) : Finset ((_ : P2) × ℝ) :=
  A.sigma (dists A)

noncomputable def triples (A : Finset P2) : Finset ((_ : P2) × (P2 × P2)) :=
  A.sigma (fun p => (A.erase p).offDiag)

noncomputable def ringPair (t : (_ : P2) × (P2 × P2)) : ((_ : P2) × ℝ) × ((_ : P2) × ℝ) :=
  (⟨t.2.1, dist t.1 t.2.1⟩, ⟨t.2.2, dist t.1 t.2.2⟩)

lemma finrank_P2 : Module.finrank ℝ P2 = 2 := finrank_euclideanSpace_fin

lemma ringPair_mem {A : Finset P2} {t : (_ : P2) × (P2 × P2)} (ht : t ∈ triples A) :
    ringPair t ∈ (rings A).offDiag := by
  obtain ⟨p, x, x'⟩ := t
  simp only [triples, mem_sigma, mem_offDiag, mem_erase] at ht
  obtain ⟨hp, ⟨hxp, hx⟩, ⟨hx'p, hx'⟩, hxx'⟩ := ht
  simp only [ringPair, rings, dists, mem_offDiag, mem_sigma, mem_image, mem_erase, ne_eq,
    Sigma.mk.inj_iff, not_and]
  exact ⟨⟨hx, p, ⟨fun h => hxp h.symm, hp⟩, rfl⟩, ⟨hx', p, ⟨fun h => hx'p h.symm, hp⟩, rfl⟩,
    fun h => absurd h hxx'⟩

lemma fiber_card_le (A : Finset P2) (b : ((_ : P2) × ℝ) × ((_ : P2) × ℝ)) :
    #{t ∈ triples A | ringPair t = b} ≤ 2 := by
  by_contra h
  obtain ⟨t1, h1, t2, h2, t3, h3, h12, h13, h23⟩ := two_lt_card.1 (not_le.1 h)
  obtain ⟨⟨c1, r1⟩, ⟨c2, r2⟩⟩ := b
  obtain ⟨p1, x1, y1⟩ := t1
  obtain ⟨p2, x2, y2⟩ := t2
  obtain ⟨p3, x3, y3⟩ := t3
  simp only [mem_filter, triples, mem_sigma, mem_offDiag, mem_erase, ringPair,
    Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq] at h1 h2 h3
  obtain ⟨⟨-, -, -, hc⟩, ⟨rfl, d11⟩, ⟨rfl, d12⟩⟩ := h1
  obtain ⟨-, ⟨rfl, d21⟩, ⟨rfl, d22⟩⟩ := h2
  obtain ⟨-, ⟨rfl, d31⟩, ⟨rfl, d32⟩⟩ := h3
  have hp12 : p1 ≠ p2 := by rintro rfl; exact h12 rfl
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_P2 hc hp12
      d11 d21 d31 d12 d22 d32 with rfl | rfl
  · exact h13 rfl
  · exact h23 rfl

lemma triples_card (A : Finset P2) :
    #(triples A) = #A * ((#A - 1) * (#A - 1) - (#A - 1)) := by
  rw [triples, card_sigma, sum_congr rfl (g := fun _ => (#A - 1) * (#A - 1) - (#A - 1))]
  · simp [sum_const, smul_eq_mul]
  · intro p hp
    rw [offDiag_card, card_erase_of_mem hp]

lemma rings_card (A : Finset P2) : #(rings A) = ∑ x ∈ A, #(dists A x) := card_sigma _ _

theorem total_rings_bound (A : Finset P2) :
    #A * ((#A - 1) * (#A - 1) - (#A - 1)) ≤
      2 * ((∑ x ∈ A, #(dists A x)) * (∑ x ∈ A, #(dists A x)) - ∑ x ∈ A, #(dists A x)) := by
  rw [← triples_card, ← rings_card, ← offDiag_card]
  calc #(triples A) ≤ 2 * #((triples A).image ringPair) :=
        card_le_mul_card_image _ 2 (fun b _ => fiber_card_le A b)
    _ ≤ 2 * #((rings A).offDiag) := by
        gcongr
        intro b hb
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hb
        exact ringPair_mem ht

theorem exists_pin_sqrt (A : Finset P2) (hA : A.Nonempty) :
    ∃ x ∈ A, (#A - 1) * (#A - 2) ≤ 2 * #A * #(dists A x) ^ 2 := by
  obtain ⟨x, hx, hmax⟩ := A.exists_max_image (fun x => #(dists A x)) hA
  refine ⟨x, hx, ?_⟩
  have hmain := total_rings_bound A
  set n := #A with hn_def
  set M := #(dists A x)
  set D := ∑ y ∈ A, #(dists A y)
  have hD : D ≤ n * M := by
    calc D ≤ ∑ _y ∈ A, M := sum_le_sum hmax
      _ = n * M := by rw [sum_const, smul_eq_mul]
  have hn : 0 < n := card_pos.2 hA
  have e : (n - 1) * (n - 2) = (n - 1) * (n - 1) - (n - 1) := by
    rw [show n - 2 = n - 1 - 1 by omega, Nat.mul_sub_one]
  have key : n * ((n - 1) * (n - 2)) ≤ n * (2 * n * M ^ 2) :=
    calc n * ((n - 1) * (n - 2)) = n * ((n - 1) * (n - 1) - (n - 1)) := by rw [e]
      _ ≤ 2 * (D * D - D) := hmain
      _ ≤ 2 * (D * D) := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
      _ ≤ 2 * ((n * M) * (n * M)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hD hD)
      _ = n * (2 * n * M ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left key hn

end PinnedDistances
