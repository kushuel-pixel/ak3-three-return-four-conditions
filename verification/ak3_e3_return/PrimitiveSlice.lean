import MiddleQuotients

/-! 中央の第一語を U = s f^k, V = xy とする枝を、全ての整数 k について除外する。
r3 と b5 はそれぞれ語 f と S の第二語 s が表す自由群の元。 -/
namespace AK3.E3ReturnQuestion.PrimitiveSlice

open Verify AtomicSemantics Candidate.AK3AtomicInvariants Candidate.AK3TwoMix
open MiddleQuotients TwoSidedD

/-- a を消す任意の表現に、商での共役条件を移す。 -/
theorem relator_image {H : Type*} [Group H] {a b c : F} (h : F →* H)
    (ha : h a = 1) (hc : Modulo a b c) : SignedConj (h b) (h c) := by
  let lift := QuotientGroup.lift (RelatorClosure a) h (by
    apply Subgroup.normalClosure_le_normal
    intro w hw
    rcases Set.mem_singleton_iff.mp hw with rfl
    exact ha)
  exact Candidate.AK3Nonconjugacy.signedConj_map lift hc

abbrev SL41 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 41)

private def x41 : SL41 := ⟨!![0,1;40,30], by rw [Matrix.det_fin_two_of]; decide +kernel⟩
private def y41 : SL41 := ⟨!![0,13;22,19], by rw [Matrix.det_fin_two_of]; decide +kernel⟩
def rho : F →* SL41 := FreeGroup.lift fun i => if i = 0 then x41 else y41

def trace41 (m : SL41) : ZMod 41 := Matrix.trace m.val

private theorem tr_conj (g h : SL41) : trace41 (g*h*g⁻¹) = trace41 h := by
  change Matrix.trace (g.val * h.val * (g⁻¹).val) = _
  rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_mul]
  rfl

/-- s と f² の像は一致し、f と f⁻¹ のトレースはどちらも16、xy のトレースは5。 -/
theorem matrix_certificate : rho b5 = rho r3 ^ 2 ∧ trace41 (rho r3) = 16 ∧
    trace41 ((rho r3)⁻¹) = 16 ∧ trace41 (rho (x*y)) = 5 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

/-- 一般の中央候補でも U がこの表現で消えれば、V のトレースは16になる。 -/
theorem trace_constraint {a b : F} (hab : Modulo a r3 b) (ha : rho a = 1) :
    trace41 (rho b) = 16 := by
  obtain ⟨g,eq | eq⟩ := relator_image rho ha hab
  · rw [eq,tr_conj,matrix_certificate.2.1]
  · rw [eq,tr_conj,matrix_certificate.2.2.1]

/-- s=f² を置いた群で f と xy は反転まで許しても共役でない。 -/
theorem square_slice_nonconjugacy : ¬ Modulo (b5 * r3 ^ (-2 : ℤ)) r3 (x*y) := by
  intro h
  have rel : rho (b5 * r3 ^ (-2 : ℤ)) = 1 := by
    rw [map_mul,map_zpow,matrix_certificate.1]
    group
  have t := trace_constraint h rel
  rw [matrix_certificate.2.2.2] at t
  exact (by decide : (5 : ZMod 41) ≠ 16) t

private def exponent : F →* Multiplicative ℤ :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (if i = 0 then -1 else 1)

private theorem short_exponents {k : ℤ} (h : Modulo (x*y) r3 (b5 * r3^k)) :
    k = 0 ∨ k = -2 := by
  have kill : exponent (x*y) = 1 := by decide +kernel
  have rf : (exponent r3).toAdd = -1 := by decide +kernel
  have bs : (exponent b5).toAdd = -1 := by decide +kernel
  obtain ⟨c,plus | minus⟩ := relator_image exponent kill h
  · have e := congrArg Multiplicative.toAdd plus
    simp only [map_mul,map_zpow,toAdd_mul,toAdd_zpow,toAdd_inv,rf,bs,zsmul_eq_mul,Int.cast_id,mul_neg_one] at e
    omega
  · have e := congrArg Multiplicative.toAdd minus
    simp only [map_mul,map_zpow,toAdd_mul,toAdd_zpow,toAdd_inv,rf,bs,zsmul_eq_mul,Int.cast_id,mul_neg_one] at e
    omega

private theorem zero_slice_nonconjugacy : ¬ Modulo b5 r3 (x*y) := by
  intro h
  have killed : sevenPointMap b5 = 1 := by decide +kernel
  have xy6 : sevenPointMap (x*y)^6 = 1 := by decide +kernel
  have f6 : sevenPointMap r3^6 ≠ 1 := by decide +kernel
  obtain ⟨g,plus | minus⟩ := signed_symm (relator_image sevenPointMap killed h)
  · exact f6 (by rw [plus,conj_pow,xy6]; simp)
  · exact f6 (by rw [minus,conj_pow,inv_pow,xy6]; simp)

/-- 中央候補 U = s f^k, V = xy はどの整数 k でも四条件を満たさない。 -/
theorem family_excluded (k : ℤ) : ¬ Conditions (b5 * r3^k) (x*y) := by
  rintro ⟨_,_,left,right⟩
  have hf : FreeGroup.mk f = r3 := by decide +kernel
  rw [hf] at left right
  rcases short_exponents right with rfl | rfl
  · exact zero_slice_nonconjugacy (by simpa using left)
  · exact square_slice_nonconjugacy left

/-- 自由簡約した中央語に対し、両側の経路と中央の一手を同時に実現する D は存在しない。 -/
theorem no_middle_step (k : ℤ) (d : Word) :
    ¬ Fits (b5 * r3^k).toWord d (x*y).toWord := by
  intro fit
  have h := (exists_fit_iff _ _ FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord).mp ⟨d,fit⟩
  exact family_excluded k (by simpa only [FreeGroup.mk_toWord] using h)

end AK3.E3ReturnQuestion.PrimitiveSlice
