import ThreeFirstMix

/-! # 中央の第二語 D を両側から照合する
右側の証人は中央から outer への順向きの列で保存する。具体例では outer から
逆向きの探索で同じ語対を作る列も併記する。高さ・総手数は制限しない。 -/
namespace AK3.E3ReturnQuestion.TwoSidedD

open Verify AtomicSemantics Candidate.AK3AtomicInvariants Candidate.AK3TwoMix
open Cyclic13 ThreeFirstMix

def Half (p q : WordState) : Prop := ∃ ms, FirstMixCount ms = 1 ∧ wordRun ms p = q

def Match (u d v : Word) : Prop :=
  wordStep .m2 (u,d) = (v,d) ∨ wordStep .m3 (u,d) = (v,d)

def Fits (u d v : Word) : Prop :=
  Half S (u,d) ∧ Match u d v ∧ Half (v,d) outer

private theorem append_run (p q : List Move) (a : WordState) :
    wordRun (p ++ q) a = wordRun q (wordRun p a) := by
  induction p generalizing a with
  | nil => rfl
  | cons m p ih => exact ih _

theorem exact_iff_fits : ExactThree outer ↔ ∃ u d v, Fits u d v := by
  constructor
  · rintro ⟨ms,count,arr⟩
    obtain ⟨pre,m,post,rfl,l,hm,r⟩ := split_three ms count
    rw [append_run] at arr
    generalize hp : wordRun pre S = p at arr
    rcases p with ⟨u,d⟩
    rcases hm with rfl | rfl
    · exact ⟨u,d,_,⟨pre,l,hp⟩,Or.inl rfl,post,r,arr⟩
    · exact ⟨u,d,_,⟨pre,l,hp⟩,Or.inr rfl,post,r,arr⟩
  · rintro ⟨u,d,v,⟨p,l,hp⟩,hm,⟨q,r,hq⟩⟩
    rcases hm with plus | minus
    · refine ⟨p ++ .m2 :: q, by simp [count_append,l,r,FirstMixCount,IsFirstMix], ?_⟩
      rw [append_run,hp,wordRun,plus,hq]
    · refine ⟨p ++ .m3 :: q, by simp [count_append,l,r,FirstMixCount,IsFirstMix], ?_⟩
      rw [append_run,hp,wordRun,minus,hq]

/-- 必要条件を実際の入口 outer と、中間語 U,D,V そのものに移す。 -/
theorem all_tests_of_fit {u d v : Word} (fit : Fits u d v) {H : Type*} [Group H] (h : F →* H) :
    (h (FreeGroup.mk f) = 1 →
      SignedConj (h (FreeGroup.mk S.2)) (h (FreeGroup.mk u)) ∧
      SignedConj (h (x*y)) (h (FreeGroup.mk v))) ∧
    (h (FreeGroup.mk u) = 1 → SignedConj (h (FreeGroup.mk f)) (h (FreeGroup.mk v))) ∧
    (h (FreeGroup.mk v) = 1 → SignedConj (h (FreeGroup.mk f)) (h (FreeGroup.mk u))) := by
  obtain ⟨⟨p,l,hp⟩,hm,⟨q,r,hq⟩⟩ := fit
  obtain ⟨s,z,hs⟩ := outer_to_short_zero
  have choose : ∃ m, (m = .m2 ∨ m = .m3) ∧ wordStep m (u,d) = (v,d) := by
    rcases hm with plus | minus
    · exact ⟨.m2,Or.inl rfl,plus⟩
    · exact ⟨.m3,Or.inr rfl,minus⟩
  obtain ⟨m,kind,step⟩ := choose
  have tail : FirstMixCount (q ++ s) = 1 := by rw [count_append,r,z]
  have arr : wordRun (p ++ m :: (q ++ s)) S = shortTarget := by
    rw [append_run,hp,wordRun,step,append_run,hq,hs]
  have result := middle_tests h p (q ++ s) m l kind tail arr
  rw [hp,step] at result
  exact result

theorem tests_of_fit {u d v : Word} (fit : Fits u d v) {H : Type*} [Group H] (h : F →* H) :
    (h (FreeGroup.mk f) = 1 →
      SignedConj (h (FreeGroup.mk S.2)) (h (FreeGroup.mk u)) ∧
      SignedConj (h (x*y)) (h (FreeGroup.mk v))) ∧
    (h (FreeGroup.mk u) = 1 → SignedConj (h (FreeGroup.mk f)) (h (FreeGroup.mk v))) :=
  ⟨(all_tests_of_fit fit h).1, (all_tests_of_fit fit h).2.1⟩

/-- f を消す商で D も消えるなら、どの第一語を選んでも3回の中央には使えない。 -/
theorem necessary_nontrivial {u d v : Word} (fit : Fits u d v) :
    quotientMap r3 (FreeGroup.mk d) ≠ 1 := by
  let h := quotientMap r3
  have rf : FreeGroup.mk f = r3 := by decide +kernel
  have bs : FreeGroup.mk S.2 = b5 := by decide +kernel
  have xy : x*y = ak (-1) := by decide +kernel
  have conditions := (tests_of_fit fit h).1 (by rw [rf]; exact quotientMap_relator _)
  intro killed
  change h (FreeGroup.mk d) = 1 at killed
  have eqUV : h (FreeGroup.mk u) = h (FreeGroup.mk v) := by
    rcases fit.2.1 with plus | minus
    · have eqn := congrArg (fun s => h (evalState s).1) plus
      rwa [eval_wordStep,groupStep,evalState,map_mul,killed,mul_one] at eqn
    · have eqn := congrArg (fun s => h (evalState s).1) minus
      rwa [eval_wordStep,groupStep,evalState,map_mul,map_inv,killed,inv_one,mul_one] at eqn
  rw [bs,xy,eqUV] at conditions
  exact Candidate.AK3Nonconjugacy.quotient_not_signedConj (-1)
    (signed_trans conditions.1 (signed_symm conditions.2))

/-- 一度だけ第一行に右乗算して両行を交換する。 -/
def swapRows : List Move := [.m1,.m4,.m3,.m1,.m5,.m1]

abbrev U := S.2
abbrev V := outer.2

theorem common_f : Half S (U,f) ∧ Half outer (V,f) ∧ Half (V,f) outer := by
  refine ⟨⟨swapRows,?_,?_⟩,⟨swapRows,?_,?_⟩,⟨swapRows,?_,?_⟩⟩ <;> decide +kernel

theorem f_never_joins (u v : Word) : ¬ Fits u f v := by
  intro fit
  apply necessary_nontrivial fit
  have same : FreeGroup.mk f = r3 := by decide +kernel
  rw [same,quotientMap_relator]

/-- f V U⁻¹ V⁻¹ U. この語は f を消しても残る。 -/
def commonD : Word := FreeGroup.reduce (f ++ V ++ FreeGroup.invRev U ++ FreeGroup.invRev V ++ U)

def conjugateFirst (w : Word) : List Move :=
  w.reverse.map fun (i,pos) => if i = 0 then (if pos then .m6 else .m7)
    else (if pos then .m8 else .m9)

private def fromLeft := swapRows ++ conjugateFirst V ++ [.m5] ++ conjugateFirst (FreeGroup.invRev V) ++ [.m4]
private def fromRight := swapRows ++ [.m4] ++ conjugateFirst (FreeGroup.invRev U) ++ [.m5] ++ conjugateFirst U
private def toRight := conjugateFirst (FreeGroup.invRev U) ++ [.m4] ++ conjugateFirst U ++ [.m5] ++ swapRows

theorem common_from_both : Half S (U,commonD) ∧ Half outer (V,commonD) ∧ Half (V,commonD) outer := by
  refine ⟨⟨fromLeft,?_,?_⟩,⟨fromRight,?_,?_⟩,⟨toRight,?_,?_⟩⟩ <;> decide +kernel

private def model {n : Nat} (a b : Equiv.Perm (Fin n)) : F →* Equiv.Perm (Fin n) :=
  FreeGroup.lift fun i => if i = 0 then a else b

private def h5 := model (n := 5)
  (Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 4 3)
  (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4)

theorem five_point_match : h5 (FreeGroup.mk f) = 1 ∧ h5 (FreeGroup.mk commonD) ≠ 1 ∧
    h5 (FreeGroup.mk U) * h5 (FreeGroup.mk commonD) = h5 (FreeGroup.mk V) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem commonD_length : commonD.length = 77 := by decide +kernel

/-- 中央の U と V の必要条件を調べる7点置換表現。 -/
def sevenPointMap : F →* Equiv.Perm (Fin 7) := model (n := 7) (Equiv.swap 4 5 * Equiv.swap 5 6)
  (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4 * Equiv.swap 5 6)

/-- V の6乗は恒等、f の6乗は非恒等。U は恒等に写る。 -/
theorem seven_point_test : sevenPointMap (FreeGroup.mk U) = 1 ∧
    sevenPointMap (FreeGroup.mk V)^6 = 1 ∧ sevenPointMap (FreeGroup.mk f)^6 ≠ 1 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

/-- 同じ7点モデルで u が消える限り、v の6乗が恒等になる候補は全て除外できる。 -/
theorem six_power_obstruction {u d v : Word} (fit : Fits u d v) (hu : sevenPointMap (FreeGroup.mk u) = 1) :
    sevenPointMap (FreeGroup.mk v)^6 ≠ 1 := by
  intro v6
  have f6 := seven_point_test.2.2
  have signed := signed_symm ((tests_of_fit fit sevenPointMap).2 hu)
  obtain ⟨c,plus | minus⟩ := signed
  · exact f6 (by rw [plus,conj_pow,v6]; simp)
  · exact f6 (by rw [minus,conj_pow,inv_pow,v6]; simp)

theorem fixed_pair_excluded (d : Word) : ¬ Fits U d V := fun fit =>
  six_power_obstruction fit seven_point_test.1 seven_point_test.2.1

end AK3.E3ReturnQuestion.TwoSidedD
