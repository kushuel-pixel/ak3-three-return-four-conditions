import Verify.AK3Nonconjugacy.Nonconjugacy
import Verify.AK3Nonconjugacy.Connection

namespace Candidate.AK3Nonconjugacy
open Verify Verify.AtomicSemantics Candidate.AK3AtomicInvariants

theorem quotient_not_signedConj (k : ℤ) :
    ¬ SignedConj (quotientMap r3 b5) (quotientMap r3 (ak k)) := by
  apply quotient_nonconjugacy_of_image_nonconjugacy factor
  intro j
  simpa only [factor_quotient] using hnn_not_signedConj j

theorem ak3_mix_count_ge_two (ms : List Move) (k : ℤ)
    (he : groupRun ms (r3, b5) = (r3, ak k)) : 2 ≤ FirstMixCount ms :=
  mix_count_ge_two_of_quotient_nonconjugacy quotient_not_signedConj ms k he

end Candidate.AK3Nonconjugacy
