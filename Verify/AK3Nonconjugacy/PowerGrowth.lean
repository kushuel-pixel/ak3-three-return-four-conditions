import Verify.AK3AtomicInvariants

/-! General, explicitly conditional power-growth lemmas.
The concrete HNN construction supplying every premise is in Nonconjugacy.lean.
These abstract lemmas alone do not assert unconditional nonconjugacy. -/
namespace Candidate.AK3Nonconjugacy

open Candidate.AK3AtomicInvariants

theorem conjugate_nat_pow {H : Type*} [Group H] (c z : H) (n : ℕ) :
    (c * z * c⁻¹) ^ n = c * z ^ n * c⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, ih]
    group

theorem powers_left_length_bound {H : Type*} [Group H]
    (L : H → ℕ) (a : H) (ha : ∀ z, L (a * z) ≤ 1 + L z)
    (n : ℕ) (z : H) : L (a ^ n * z) ≤ n + L z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := ha (a ^ n * z)
    rw [pow_succ', mul_assoc]
    omega

theorem not_conjugate_of_power_growth {H : Type*} [Group H]
    (L : H → ℕ) (a b : H) (h_one : L 1 = 0)
    (h_conjugator : ∀ c : H, ∃ C : ℕ, ∀ z : H,
      L (c * z) ≤ C + L z ∧ L (c⁻¹ * z) ≤ C + L z)
    (h_a : ∀ z : H, L (a * z) ≤ 1 + L z)
    (h_b : ∀ n : ℕ, L (b ^ n) = 3 * n)
    (c : H) : a ≠ c * b * c⁻¹ := by
  intro he
  obtain ⟨C, hC⟩ := h_conjugator c
  let N : ℕ := C + 1
  have hc : L c ≤ C := by simpa [h_one] using (hC 1).1
  have hpower : b ^ N = c⁻¹ * a ^ N * c := by
    rw [he, conjugate_nat_pow]
    group
  have hleft := (hC (a ^ N * c)).2
  have hmiddle := powers_left_length_bound L a h_a N c
  have hfull : L (b ^ N) ≤ C + (N + C) := by
    rw [hpower, mul_assoc]
    exact hleft.trans (Nat.add_le_add_left
      (hmiddle.trans (Nat.add_le_add_left hc N)) C)
  rw [h_b] at hfull
  dsimp [N] at hfull
  omega

theorem not_signedConj_of_power_growth {H : Type*} [Group H]
    (L : H → ℕ) (a b : H) (h_one : L 1 = 0)
    (h_conjugator : ∀ c : H, ∃ C : ℕ, ∀ z : H,
      L (c * z) ≤ C + L z ∧ L (c⁻¹ * z) ≤ C + L z)
    (h_a : ∀ z : H,
      L (a * z) ≤ 1 + L z ∧ L (a⁻¹ * z) ≤ 1 + L z)
    (h_b : ∀ n : ℕ, L (b ^ n) = 3 * n) : ¬ SignedConj b a := by
  rintro ⟨c, he | he⟩
  · exact not_conjugate_of_power_growth L a b h_one h_conjugator
      (fun z => (h_a z).1) h_b c he
  · have hi : a⁻¹ = c * b * c⁻¹ := by
      rw [he]
      group
    exact not_conjugate_of_power_growth L a⁻¹ b h_one h_conjugator
      (fun z => (h_a z).2) h_b c hi

end Candidate.AK3Nonconjugacy
