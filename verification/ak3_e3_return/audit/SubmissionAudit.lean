import ShortCentral

/-! 応募原稿の定理文と、それらの証明が推移的に使う公理を表示する。 -/
namespace AK3.E3ReturnQuestion

-- Theorems 1 and 2 in the paper.
#check SecondMixQuestion.three_iff
#print axioms SecondMixQuestion.three_iff
#check TerminalPowers.terminal_iff
#print axioms TerminalPowers.terminal_iff

-- The move semantics and the obstruction for at most two second-row multiplications.
#print axioms Verify.AtomicSemantics.eval_wordRun
#print axioms SecondMix.modulo_of_two

-- Finite exclusion and the two explicit outer-cover hypotheses for the length bound.
#check ShortCentral.table_sizes
#print axioms ShortCentral.table_sizes
#check ShortCentral.excluded
#print axioms ShortCentral.excluded
#check ShortCentral.length_bound_of_outer_cover
#print axioms ShortCentral.length_bound_of_outer_cover

end AK3.E3ReturnQuestion
