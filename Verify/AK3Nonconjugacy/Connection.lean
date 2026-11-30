import Verify.AK3AtomicInvariants

/-! Explicitly conditional composition lemmas. Main.lean supplies the concrete
quotient-nonconjugacy proof and states the unconditional requested results. -/
namespace Candidate.AK3Nonconjugacy

open Verify Verify.AtomicSemantics Candidate.AK3AtomicInvariants

theorem signedConj_map {H K : Type*} [Group H] [Group K]
    (f : H →* K) {b a : H} (h : SignedConj b a) : SignedConj (f b) (f a) := by
  rcases h with ⟨c, he | he⟩
  · refine ⟨f c, Or.inl ?_⟩
    simpa using congrArg f he
  · refine ⟨f c, Or.inr ?_⟩
    simpa using congrArg f he

theorem quotient_nonconjugacy_of_image_nonconjugacy
    {H : Type*} [Group H] (f : RelatorQuotient r3 →* H)
    (h : ∀ k : ℤ,
      ¬ SignedConj (f (quotientMap r3 b5)) (f (quotientMap r3 (ak k)))) :
    ∀ k : ℤ, ¬ SignedConj (quotientMap r3 b5) (quotientMap r3 (ak k)) := by
  intro k he
  exact h k (signedConj_map f he)

theorem mix_count_ge_two_of_quotient_nonconjugacy
    (hn : ∀ k : ℤ, ¬ SignedConj (quotientMap r3 b5) (quotientMap r3 (ak k)))
    (ms : List Move) (k : ℤ) (he : groupRun ms (r3, b5) = (r3, ak k)) :
    2 ≤ FirstMixCount ms := by
  have hz : FirstMixCount ms ≠ 0 := by
    intro hc
    exact hn k (ak3_zero_mix_necessary ms k ((noFirstMix_iff_count_zero ms).2 hc) he)
  have ho : FirstMixCount ms ≠ 1 := by
    intro hc
    exact ak3_one_mix_not_endpoint ms k hc he
  omega

end Candidate.AK3Nonconjugacy
