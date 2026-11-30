import TwoSidedD

/-! 中央の第一語 U,V を固定したとき、共通の第二語 D が存在するための必要十分条件。
自由簡約語を用い、第一行への右乗算以外の操作回数と途中の高さには上限を置かない。 -/
namespace AK3.E3ReturnQuestion.MiddleQuotients

open Verify AtomicSemantics Candidate.AK3AtomicInvariants Candidate.AK3TwoMix
open Cyclic13 ThreeFirstMix TwoSidedD

/-- a を関係式とする商で、b と c が反転を許して共役になる。 -/
def Modulo (a b c : F) : Prop := SignedConj (quotientMap a b) (quotientMap a c)

private def Path (n : Nat) (p q : GroupState) : Prop :=
  ∃ ms, FirstMixCount ms = n ∧ groupRun ms p = q

private theorem append_run (p q : List Move) (a : GroupState) :
    groupRun (p ++ q) a = groupRun q (groupRun p a) := by
  induction p generalizing a with
  | nil => rfl
  | cons m p ih => exact ih _

private theorem chain {p q r : GroupState} {i j : Nat} (l : Path i p q) (t : Path j q r) :
    Path (i+j) p r := by
  obtain ⟨ms,h,e⟩ := l
  obtain ⟨ns,k,v⟩ := t
  exact ⟨ms ++ ns, by rw [count_append,h,k], by rw [append_run,e,v]⟩

private theorem stay (p : GroupState) : Path 0 p p := ⟨[],rfl,rfl⟩

private theorem conj_second (a g : F) : ∀ b : F, Path 0 (a,b) (a,g*b*g⁻¹) := by
  induction g using FreeGroup.induction_on with
  | one => intro b; simpa using stay (a,b)
  | of i =>
    intro b
    fin_cases i
    · exact ⟨[.m10],rfl,rfl⟩
    · exact ⟨[.m12],rfl,rfl⟩
  | inv_of i _ =>
    intro b
    fin_cases i
    · exact ⟨[.m11],rfl,by simp [groupRun,groupStep,Verify.X,Verify.x]⟩
    · exact ⟨[.m13],rfl,by simp [groupRun,groupStep,Verify.Y,Verify.y]⟩
  | mul g h ig ih =>
    intro b
    simpa [mul_assoc] using chain (ih b) (ig (h*b*h⁻¹))

private def Appendable (a k : F) : Prop := ∀ b : F, Path 0 (a,b) (a,b*k)

private theorem append_product {a k l : F} (hk : Appendable a k) (hl : Appendable a l) :
    Appendable a (k*l) := by
  intro b
  simpa [mul_assoc] using chain (hk b) (hl (b*k))

private theorem append_conjugate {a k : F} (hk : Appendable a k) (g : F) :
    Appendable a (g*k*g⁻¹) := by
  intro b
  have walk := chain (chain (conj_second a g⁻¹ b) (hk _)) (conj_second a g _)
  simpa [mul_assoc] using walk

private theorem append_normal (a k : F) (hk : k ∈ RelatorClosure a) : Appendable a k := by
  suffices h : Appendable a k ∧ Appendable a k⁻¹ from h.1
  refine Subgroup.closure_induction (fun z hz => ?_) ?_ (fun z w _ _ iz iw => ?_)
    (fun z _ iz => ?_) hk
  · obtain ⟨w,hw,hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    have e : w = a := hw
    subst w
    obtain ⟨g,rfl⟩ := isConj_iff.mp hconj
    have plus : Appendable a a := fun _ => ⟨[.m4],rfl,rfl⟩
    have minus : Appendable a a⁻¹ := fun _ => ⟨[.m5],rfl,rfl⟩
    exact ⟨append_conjugate plus g, by simpa [mul_assoc] using append_conjugate minus g⟩
  · have e : Appendable a 1 := fun b => by simpa using stay (a,b)
    simpa using And.intro e e
  · exact ⟨append_product iz.1 iw.1, by simpa using append_product iw.2 iz.2⟩
  · exact ⟨iz.2,by simpa using iz.1⟩

private theorem zero_of_modulo {a b t : F} (h : Modulo a b t) : Path 0 (a,b) (a,t) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (RelatorClosure a) c
  change quotientMap a g = c at hg
  subst c
  have lift_eq {z : F} (walk : Path 0 (a,b) (a,z)) (e : quotientMap a t = quotientMap a z) :
      Path 0 (a,b) (a,t) := by
    have kernel : z⁻¹*t ∈ RelatorClosure a := (QuotientGroup.eq_one_iff _).mp
      (show quotientMap a (z⁻¹*t) = 1 by rw [map_mul,map_inv,e,inv_mul_cancel])
    simpa using chain walk (append_normal a _ kernel z)
  rcases h with plus | minus
  · exact lift_eq (conj_second a g b) (by simpa using plus)
  · have inv : Path 0 (a,b) (a,b⁻¹) := ⟨[.m1],rfl,rfl⟩
    exact lift_eq (chain inv (conj_second a g b⁻¹)) (by simpa using minus)

private theorem swap (a b : F) : Path 1 (a,b) (b,a) := by
  refine ⟨swapRows,rfl,?_⟩
  simp [swapRows,groupRun,groupStep,mul_assoc]

/-- 第一語を a に戻す区間で、第一行への右乗算なしに実現できる変化。 -/
theorem zero_mix_iff (a b c : F) :
    (∃ ms, FirstMixCount ms = 0 ∧ groupRun ms (a,b) = (a,c)) ↔ Modulo a b c := by
  constructor
  · rintro ⟨ms,count,arr⟩
    have h := (quotient_run ms a b ((noFirstMix_iff_count_zero ms).mpr count)).2
    rwa [arr] at h
  · exact zero_of_modulo

/-- 入口の第二語は f を消した商で xy と反転を許して共役。 -/
theorem outer_short : Modulo (FreeGroup.mk f) (FreeGroup.mk outer.2) (x*y) := by
  obtain ⟨ms,count,arr⟩ := outer_to_short_zero
  apply (zero_mix_iff _ _ _).mp
  refine ⟨ms,count,?_⟩
  change groupRun ms (evalState outer) = evalState shortTarget
  rw [← eval_wordRun,arr]

/-- 両端の条件と、U と V をそれぞれ消した商での条件。 -/
def Conditions (u v : F) : Prop :=
  let r := FreeGroup.mk f
  Modulo r (FreeGroup.mk S.2) u ∧ Modulo r (FreeGroup.mk outer.2) v ∧
    Modulo u r v ∧ Modulo v r u

private theorem necessary {u d v : Word} (fit : Fits u d v) :
    Conditions (FreeGroup.mk u) (FreeGroup.mk v) := by
  have sides := (all_tests_of_fit fit (quotientMap (FreeGroup.mk f))).1 (quotientMap_relator _)
  exact ⟨sides.1, signed_trans outer_short sides.2,
    (all_tests_of_fit fit (quotientMap (FreeGroup.mk u))).2.1 (quotientMap_relator _),
    (all_tests_of_fit fit (quotientMap (FreeGroup.mk v))).2.2 (quotientMap_relator _)⟩

private theorem as_half {p q : WordState} (hp : ReducedState p) (hq : ReducedState q)
    (path : Path 1 (evalState p) (evalState q)) : Half p q := by
  obtain ⟨ms,count,arr⟩ := path
  refine ⟨ms,count,?_⟩
  rw [wordRun_canonical ms p hp,arr]
  exact Prod.ext (FreeGroup.toWord_mk.trans hq.1.reduce_eq)
    (FreeGroup.toWord_mk.trans hq.2.reduce_eq)

/-- 任意の簡約済み両端について、第一行への右乗算ちょうど一回を二つの商で判定する。 -/
theorem one_mix_iff {p q : WordState} (hp : ReducedState p) (hq : ReducedState q) :
    Half p q ↔ Modulo (evalState p).1 (evalState p).2 (evalState q).1 ∧
      Modulo (evalState q).1 (evalState p).1 (evalState q).2 := by
  constructor
  · rintro ⟨ms,count,arr⟩
    exact ⟨(one_mix_ends (quotientMap (evalState p).1) count arr).1 (quotientMap_relator _),
      signed_symm ((one_mix_ends (quotientMap (evalState q).1) count arr).2 (quotientMap_relator _))⟩
  · rintro ⟨left,right⟩
    exact as_half hp hq (chain (chain (zero_of_modulo left) (swap _ _)) (zero_of_modulo right))

private theorem reduced_S : ReducedState S := by
  constructor <;> apply FreeGroup.IsReduced.of_reduce_eq <;> decide +kernel

private theorem reduced_outer : ReducedState outer := by
  constructor <;> apply FreeGroup.IsReduced.of_reduce_eq <;> decide +kernel

/-- 4条件から、具体的な共通第二語 U⁻¹V と中央の正の右乗算を実現する。 -/
theorem fits_difference {u v : Word} (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v)
    (h : Conditions (FreeGroup.mk u) (FreeGroup.mk v)) :
    Fits u ((FreeGroup.mk u)⁻¹ * FreeGroup.mk v).toWord v := by
  let r := FreeGroup.mk f
  let a := FreeGroup.mk u
  let b := FreeGroup.mk v
  let d := a⁻¹*b
  obtain ⟨left,right,ab,ba⟩ := h
  have atA : Modulo a r d := by
    simpa [Modulo,d,quotientMap_relator] using ab
  have atB : Modulo b r d := by
    simpa [Modulo,d,quotientMap_relator] using signed_inv ba
  have leftPath := chain (chain (zero_of_modulo left) (swap r a)) (zero_of_modulo atA)
  have rightPath := chain (chain (zero_of_modulo (signed_symm atB)) (swap b r))
    (zero_of_modulo (signed_symm right))
  have middle : wordStep .m2 (u,d.toWord) = (v,d.toWord) := by
    refine Prod.ext ?_ rfl
    change FreeGroup.reduce (u ++ d.toWord) = v
    rw [← FreeGroup.toWord_mk, ← FreeGroup.mul_mk, FreeGroup.mk_toWord]
    change (a*(a⁻¹*b)).toWord = v
    simp [b,FreeGroup.toWord_mk,hv.reduce_eq]
  refine ⟨as_half reduced_S ⟨hu,FreeGroup.isReduced_toWord (x := d)⟩ ?_, Or.inl middle,
    as_half ⟨hv,FreeGroup.isReduced_toWord (x := d)⟩ reduced_outer ?_⟩
  · change Path 1 (r,FreeGroup.mk S.2) (a,FreeGroup.mk d.toWord)
    rwa [FreeGroup.mk_toWord]
  · change Path 1 (b,FreeGroup.mk d.toWord) (r,FreeGroup.mk outer.2)
    rwa [FreeGroup.mk_toWord]

/-- 中央の第一語 U,V に対する接続の必要十分条件。 -/
theorem exists_fit_iff (u v : Word) (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v) :
    (∃ d, Fits u d v) ↔ Conditions (FreeGroup.mk u) (FreeGroup.mk v) :=
  ⟨fun ⟨_,h⟩ => necessary h, fun h => ⟨_,fits_difference hu hv h⟩⟩

/-- 固定した入口に第一行への右乗算3回で届くという問いを、自由群の2元に帰着する。 -/
theorem exact_three_iff : ExactThree outer ↔ ∃ u v : F, Conditions u v := by
  rw [exact_iff_fits]
  constructor
  · rintro ⟨u,d,v,fit⟩
    exact ⟨_,_,necessary fit⟩
  · rintro ⟨a,b,h⟩
    have cond : Conditions (FreeGroup.mk a.toWord) (FreeGroup.mk b.toWord) := by
      rwa [FreeGroup.mk_toWord,FreeGroup.mk_toWord]
    obtain ⟨d,fit⟩ := (exists_fit_iff a.toWord b.toWord FreeGroup.isReduced_toWord
      FreeGroup.isReduced_toWord).mpr cond
    exact ⟨_,d,_,fit⟩

end AK3.E3ReturnQuestion.MiddleQuotients
