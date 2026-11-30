import Mathlib.GroupTheory.HNNExtension

namespace Candidate.AK3Nonconjugacy
open HNNExtension
variable {G : Type*} [Group G] {A B : Subgroup G}
variable (φ : A ≃* B) (d : NormalWord.TransversalPair G A B)

noncomputable def hnnLength (g : HNNExtension G A B φ) : ℕ :=
  ((NormalWord.equiv φ d) g).toList.length

@[simp] theorem hnnLength_one : hnnLength φ d 1 = 0 := by
  simp [hnnLength, NormalWord.equiv, NormalWord.empty]

theorem hnnLength_of_mul (g : G) (z : HNNExtension G A B φ) :
    hnnLength φ d (HNNExtension.of g * z) = hnnLength φ d z := by
  simp [hnnLength, NormalWord.equiv, mul_smul, NormalWord.of_smul_eq_smul]

theorem unitsSMul_length_le (u : ℤˣ) (w : NormalWord d) :
    (NormalWord.unitsSMul φ u w).toList.length ≤ w.toList.length + 1 := by
  rw [NormalWord.unitsSMul]
  split_ifs with hcan
  · cases w using NormalWord.consRecOn with
    | ofGroup => simp [NormalWord.Cancels] at hcan
    | cons g v w h1 h2 =>
      simp [NormalWord.unitsSMulWithCancel, NormalWord.consRecOn_cons]
      omega
  · simp

theorem hnnLength_tpow_mul (u : ℤˣ) (z : HNNExtension G A B φ) :
    hnnLength φ d (HNNExtension.t ^ (u:ℤ) * z) ≤ 1 + hnnLength φ d z := by
  simpa [hnnLength, NormalWord.equiv, mul_smul, NormalWord.t_pow_smul_eq_unitsSMul,
    Nat.add_comm] using unitsSMul_length_le φ d u ((NormalWord.equiv φ d) z)

theorem hnnLength_left_bound (c : HNNExtension G A B φ) :
    ∃ C : ℕ, ∀ z, hnnLength φ d (c*z) ≤ C + hnnLength φ d z ∧
      hnnLength φ d (c⁻¹*z) ≤ C + hnnLength φ d z := by
  induction c using HNNExtension.induction_on with
  | of g =>
    refine ⟨0, fun z => ?_⟩
    simp [hnnLength_of_mul, ← map_inv]
  | t =>
    refine ⟨1, fun z => ⟨?_, ?_⟩⟩
    · simpa using hnnLength_tpow_mul φ d 1 z
    · simpa using hnnLength_tpow_mul φ d (-1) z
  | mul a b ha hb =>
    obtain ⟨C, hC⟩ := ha
    obtain ⟨D, hD⟩ := hb
    refine ⟨C+D, fun z => ⟨?_, ?_⟩⟩
    · have h₁ := (hC (b*z)).1
      have h₂ := (hD z).1
      simpa only [mul_assoc] using (show hnnLength φ d (a*(b*z)) ≤ C+D+hnnLength φ d z by omega)
    · have h₁ := (hD (a⁻¹*z)).2
      have h₂ := (hC z).2
      simpa only [mul_inv_rev, mul_assoc] using
        (show hnnLength φ d (b⁻¹*(a⁻¹*z)) ≤ C+D+hnnLength φ d z by omega)
  | inv a ha =>
    obtain ⟨C, hC⟩ := ha
    exact ⟨C, fun z => by simpa using And.intro (hC z).2 (hC z).1⟩

theorem hnnLength_reduced (w : NormalWord.ReducedWord G A B) :
    hnnLength φ d (w.prod φ) = w.toList.length := by
  have hp : ((NormalWord.equiv φ d) (w.prod φ)).toReducedWord.prod φ = w.prod φ :=
    (NormalWord.equiv φ d).symm_apply_apply (w.prod φ)
  have he := congrArg List.length (ReducedWord.map_fst_eq_and_of_prod_eq φ hp).1
  simpa [hnnLength] using he

end Candidate.AK3Nonconjugacy
