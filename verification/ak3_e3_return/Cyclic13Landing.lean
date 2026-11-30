import E3ReturnQuestion
import Verify.AK3Nonconjugacy.Main
import Verify.AK3TwoMix.Core

/-!
# 巡回長13の具体的な着地点

S の第二語 xxYYYYYXyyyyy の第2・第3文字を入れ替えた語を調べる。
語の比較に使った入れ替えを AC 操作には含めない。実経路は以下の16手。
-/
namespace AK3.E3ReturnQuestion.Cyclic13

open Verify AtomicSemantics
open Verify.ReducedWords (xLetter XLetter yLetter YLetter)
open Candidate.AK3AtomicInvariants Candidate.AK3TwoMix

def landingPair : WordState :=
  (f, [xLetter, YLetter, xLetter] ++ List.replicate 4 YLetter ++
      [XLetter] ++ List.replicate 5 yLetter)

def fromE3 : List Move :=
  [.m12,.m12,.m12,.m12,.m11,.m5,.m10,.m12,.m11,.m4,.m10,.m13,.m13,.m13,.m13,.m13]

def backToE3 : List Move :=
  [.m12,.m12,.m12,.m12,.m12,.m11,.m5,.m10,.m13,.m11,.m4,.m10,.m13,.m13,.m13,.m13]

theorem witness : wordRun fromE3 E3 = landingPair ∧ fromE3.length = 16 ∧
    peak fromE3 E3 = 22 ∧ wordRun backToE3 landingPair = E3 ∧
    peak backToE3 landingPair = 22 := by decide +kernel

def outer : WordState := wordStep .m4 landingPair

theorem actual_entry : Entry outer .m5 ∧ wordStep .m5 outer = landingPair := by
  have stepBack : wordStep .m5 outer = landingPair := by decide +kernel
  refine ⟨⟨by decide +kernel, backToE3, ?_, ?_⟩, stepBack⟩
  · rw [stepBack]
    exact witness.2.2.2.1
  · rw [stepBack, witness.2.2.2.2]
    decide

private def counts (w : Word) : List Nat :=
  [w.count xLetter, w.count XLetter, w.count yLetter, w.count YLetter]

/-- 右乗算 m4 で出て m5 で戻る辺に関する観測量。 -/
def signature (q : WordState) :=
  (q.1, height q, height (wordStep .m4 q), counts q.2,
    (FreeGroup.reduceCyclically q.2).length,
    (FreeGroup.reduceCyclically (wordStep .m4 q).2).length)

theorem same_signature : signature landingPair = signature S ∧
    signature S = (f, 22, 31, [2,1,5,5], 13, 22) ∧ landingPair ≠ S :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem same_cancellation (q : WordState) (hq : q = landingPair ∨ q = S) :
    (wordStep .m4 q).2 = q.2 ++ f ∧ f.length = 9 ∧
    wordStep .m5 (wordStep .m4 q) = q := by
  rcases hq with rfl | rfl <;> decide +kernel

/-- S に真、E₃ に偽となる低領域の閉条件は、両着地点を区別する必要がある。 -/
theorem closed_filter_must_distinguish {P : WordState → Prop}
    (closed : ClosedBelow28 P) (start : P S) (notEnd : ¬ P E3) :
    P S ∧ ¬ P landingPair := by
  refine ⟨start, fun hp => notEnd (capped_preserves closed ?_ hp)⟩
  exact ⟨backToE3, witness.2.2.2.1, by rw [witness.2.2.2.2]; decide⟩

/-- これらの観測量をどのように組み合わせても、前回の低領域フィルターを作れない。 -/
theorem no_signature_filter (test : (Word × Nat × Nat × List Nat × Nat × Nat) → Prop)
    (start : test (signature S)) (notEnd : ¬ test (signature E3)) :
    ¬ ClosedBelow28 (fun q => test (signature q)) := by
  intro closed
  have fails := (closed_filter_must_distinguish closed start notEnd).2
  exact fails (same_signature.1.symm ▸ start)

/-! ### 商で区別できる範囲
一般の到達判定に進む前に、高さを制限せず第一行への右乗算が高々2回の経路を検査する。
-/
private abbrev proj := quotientMap r3

private theorem eval_S : evalState S = (r3, b5) := by decide +kernel

/-- 任意の語対への持ち上げ。商での終点が (1, xy) なら既存の二混合障害が使える。 -/
theorem three_first_mixes_of_projected_target (q : WordState)
    (first : proj (evalState q).1 = 1)
    (second : proj (evalState q).2 = proj (ak (-1)))
    (ms : List Move) (arrives : wordRun ms S = q) : 3 ≤ FirstMixCount ms := by
  by_contra! small
  have evaluated : groupRun ms (r3,b5) = evalState q := by
    rw [← eval_S, ← eval_wordRun, arrives]
  have image := map_groupRun proj ms r3 b5
  have target : runH (proj x) (proj y) ms (1, proj b5) = (1, proj (ak (-1))) := by
    simpa only [evaluated, first, second, quotientMap_relator] using image.symm
  exact Candidate.AK3Nonconjugacy.quotient_not_signedConj (-1)
    (return_signedConj_of_mix_count_le_two _ _ _ _ ms (by omega) target)

private theorem landing_image : proj (evalState landingPair).2 = proj (ak (-1)) := by
  let a : F := x * Y ^ 4 * x
  have wordEq : (evalState landingPair).2 = a * r3 * a⁻¹ * ak (-1) := by decide +kernel
  rw [wordEq]
  simp only [map_mul, map_inv, quotientMap_relator, mul_one, mul_inv_cancel, one_mul]

/-- 着地点とその一手前の外側状態の双方に同じ回数下界がつく。 -/
theorem entrance_requires_three (q : WordState) (hq : q = outer ∨ q = landingPair)
    (ms : List Move) (arrives : wordRun ms S = q) : 3 ≤ FirstMixCount ms := by
  apply three_first_mixes_of_projected_target q _ _ ms arrives
  · have firstEq : (evalState q).1 = r3 := by rcases hq with rfl | rfl <;> decide +kernel
    rw [firstEq, quotientMap_relator]
  · rcases hq with rfl | rfl
    · have productEq : (evalState outer).2 = (evalState landingPair).2 * r3 := by decide +kernel
      rw [productEq, map_mul, quotientMap_relator, mul_one, landing_image]
    · exact landing_image

end AK3.E3ReturnQuestion.Cyclic13
