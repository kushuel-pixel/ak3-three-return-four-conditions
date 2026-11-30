import FirstConjugacy

/-! 第二語への右乗算を二回まで許した帰還の必要条件。 -/
namespace AK3.E3ReturnQuestion.SecondMix

open Verify AtomicSemantics Candidate.AK3AtomicInvariants Candidate.AK3TwoMix
open SurvivingPivots

/-- 二行を交換したときの同じ操作。 -/
def swapMove : Move → Move
  | .m0 => .m1 | .m1 => .m0
  | .m2 => .m4 | .m3 => .m5 | .m4 => .m2 | .m5 => .m3
  | .m6 => .m10 | .m7 => .m11 | .m8 => .m12 | .m9 => .m13
  | .m10 => .m6 | .m11 => .m7 | .m12 => .m8 | .m13 => .m9

/-- m4 と m5 の合計回数。 -/
def secondMixCount (ms : List Move) : Nat :=
  ms.countP fun m => m == .m4 || m == .m5

theorem swap_count (ms : List Move) :
    FirstMixCount (ms.map swapMove) = secondMixCount ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    cases m <;>
      simp [swapMove, FirstMixCount, IsFirstMix, secondMixCount, Nat.add_comm] at ih ⊢ <;> omega

private theorem swap_run {H : Type*} [Group H] (a b : H) (ms : List Move) (s : H × H) :
    runH a b (ms.map swapMove) s.swap = (runH a b ms s).swap := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    have step : stepH a b (swapMove m) s.swap = (stepH a b m s).swap := by
      obtain ⟨r,t⟩ := s
      cases m <;> rfl
    simpa only [List.map_cons, runH, step] using ih (stepH a b m s)

/-- 始点と終点の第二語が同じなら、その語を消した商に二回以下の経路の障害がある。 -/
theorem modulo_of_two {ms : List Move} {u v b : Word}
    (walk : wordRun ms (u,b) = (v,b)) (few : secondMixCount ms ≤ 2) :
    MiddleQuotients.Modulo (FreeGroup.mk b) (FreeGroup.mk u) (FreeGroup.mk v) := by
  let φ := quotientMap (FreeGroup.mk b)
  have walkG : groupRun ms (FreeGroup.mk u, FreeGroup.mk b) =
      (FreeGroup.mk v, FreeGroup.mk b) := by
    have arrived := congrArg evalState walk
    rw [eval_wordRun] at arrived
    exact arrived
  have mapped := map_groupRun φ ms (FreeGroup.mk u) (FreeGroup.mk b)
  rw [walkG] at mapped
  have swapped := swap_run (φ x) (φ y) ms (φ (FreeGroup.mk u), φ (FreeGroup.mk b))
  rw [← mapped] at swapped
  have kill : φ (FreeGroup.mk b) = 1 := quotientMap_relator _
  apply return_signedConj_of_mix_count_le_two (φ x) (φ y) _ _ (ms.map swapMove)
  · rwa [swap_count]
  · simpa only [Prod.swap, kill] using swapped

/-- w が f の正規閉包に入るとき、中間の第二語 d での照合に成功すれば、
最後の第二語の復元も可能。 -/
theorem via_changed_pivot {w f b d : F} (kill : quotientMap f w = 1)
    (changeSecond : MiddleQuotients.Modulo w b d)
    (changeFirst : MiddleQuotients.Modulo d w f) :
    UnrestrictedPaths.Chain (w,b) (f,b) := by
  have restore : MiddleQuotients.Modulo f d b := signed_symm
    (PrimitiveSlice.relator_image (quotientMap f) kill changeSecond)
  have flip : UnrestrictedPaths.Link (w,b) (b,w) := .next (signed_refl _)
  exact (((Relation.ReflTransGen.single flip).tail (.next changeSecond)).tail
    (.next changeFirst)).tail (.next restore)

theorem exceptional_needs_three {ms : List Move}
    (walk : wordRun ms (FirstConjugacy.exceptional.toWord,E3.2) = E3) :
    3 ≤ secondMixCount ms := by
  by_contra! few
  have h := modulo_of_two (u := FirstConjugacy.exceptional.toWord) (v := f)
    (b := E3.2) walk (by omega)
  rw [FreeGroup.mk_toWord] at h
  have pivot_eq : FreeGroup.mk E3.2 = pivot 4 := by decide +kernel
  have first_eq : FreeGroup.mk f = r3 := by decide +kernel
  rw [pivot_eq, first_eq] at h
  exact FirstConjugacy.exceptional_fails_pivot h

-- 表の p = 17 の表現を射影直線の18点上の置換として書く（17 は無限遠点）。
private def detector : F →* Equiv.Perm (Fin 18) := FreeGroup.lift fun i =>
  if i = 0 then
    Equiv.swap 1 16 * Equiv.swap 2 15 * Equiv.swap 3 14 * Equiv.swap 4 13 *
      Equiv.swap 5 12 * Equiv.swap 6 11 * Equiv.swap 7 10 * Equiv.swap 8 9
  else
    [0,7,9,16].formPerm * [1,4,14,10].formPerm *
      [2,12,15,6].formPerm * [3,17,13,8].formPerm

/-- 同じ33文字の例で、初手 m4, m5 のどちらの第二語も照合に使えない。 -/
theorem exceptional_changed_pivots :
    let w := FirstConjugacy.exceptional
    ¬ MiddleQuotients.Modulo (pivot 4 * w) w r3 ∧
    ¬ MiddleQuotients.Modulo (pivot 4 * w⁻¹) w r3 := by
  let w := FirstConjugacy.exceptional
  have same : detector (pivot 4) = detector w := Equiv.ext (by decide +kernel)
  have square : detector w ^ 2 = 1 := Equiv.ext (by decide +kernel)
  have different : detector r3 ^ 2 ≠ 1 := fun h =>
    (by decide +kernel : (detector r3 ^ 2) (0 : Fin 18) ≠ 0) (DFunLike.congr_fun h 0)
  have obstruct {d : F} (kill : detector d = 1) : ¬ MiddleQuotients.Modulo d w r3 :=
    fun h => FirstConjugacy.separated_by_power square different
      (PrimitiveSlice.relator_image detector kill h)
  exact ⟨obstruct (by rw [map_mul, same, ← pow_two, square]),
    obstruct (by rw [map_mul, map_inv, same, mul_inv_cancel])⟩

end AK3.E3ReturnQuestion.SecondMix
