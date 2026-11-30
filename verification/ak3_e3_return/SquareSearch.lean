import SecondMixQuestion

/-! 高さ44の三回問題のうち、U=(g w g⁻¹)b₄⁻², V=xy とする場合の有限像による反証。 -/
namespace AK3.E3ReturnQuestion.SquareSearch

open Verify AtomicSemantics Candidate.AK3AtomicInvariants Candidate.AK3TwoMix
open MiddleQuotients SurvivingPivots

/-- 表現で g w g⁻¹ と b² が一致し、b と v が符号付き非共役なら、この g は使えない。 -/
theorem image_obstruction {H : Type*} [Group H] (φ : F →* H) {g w b v : F}
    (eq : φ g * φ w * (φ g)⁻¹ = (φ b)^2) (apart : ¬ SignedConj (φ b) (φ v)) :
    ¬ Modulo ((g*w*g⁻¹)*b^(-2 : ℤ)) b v := by
  have kill : φ ((g*w*g⁻¹)*b^(-2 : ℤ)) = 1 := by
    rw [map_mul,map_mul,map_mul,map_inv,map_zpow,eq]
    group
  exact fun h => apart (PrimitiveSlice.relator_image φ kill h)

/-- w と b² がともに消えれば、g を自由群全体で動かしても同じ反証が成立する。 -/
theorem all_conjugators {H : Type*} [Group H] (φ : F →* H) {w b v : F}
    (hw : φ w = 1) (hb : (φ b)^2 = 1) (apart : ¬ SignedConj (φ b) (φ v)) (g : F) :
    ¬ Modulo ((g*w*g⁻¹)*b^(-2 : ℤ)) b v :=
  image_obstruction φ (by rw [hw,hb,mul_one,mul_inv_cancel]) apart

/-- 同じ障害が w, b² の正規閉包全体に及ぶ。 -/
theorem normal_closure_obstruction {H : Type*} [Group H] (φ : F →* H) {w b v u : F}
    (hw : φ w = 1) (hb : (φ b)^2 = 1) (apart : ¬ SignedConj (φ b) (φ v))
    (hu : u ∈ RelatorClosure w ⊔ RelatorClosure (b^2)) : ¬ Modulo u b v := by
  have includeKer {a : F} (h : φ a = 1) : RelatorClosure a ≤ φ.ker := by
    apply Subgroup.normalClosure_le_normal
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    exact h
  have killed : φ u = 1 := (sup_le (includeKer hw) (includeKer (by rwa [map_pow] : φ (b^2) = 1))) hu
  exact fun h => apart (PrimitiveSlice.relator_image φ killed h)

private theorem modulo_conjugate (r h a b : F) :
    Modulo (h*r*h⁻¹) a b ↔ Modulo r a b := by
  constructor
  · apply PrimitiveSlice.relator_image (quotientMap r)
    simp only [map_mul,map_inv,quotientMap_relator,mul_one,mul_inv_cancel]
  · apply PrimitiveSlice.relator_image (quotientMap (h*r*h⁻¹))
    let φ := quotientMap (h*r*h⁻¹)
    have kill : φ (h*r*h⁻¹) = 1 := quotientMap_relator _
    rw [map_mul,map_mul,map_inv] at kill
    change φ r = 1
    calc
      _ = (φ h)⁻¹ * (φ h * φ r * (φ h)⁻¹) * φ h := by group
      _ = 1 := by rw [kill]; group

/-- h と bⁱ h wʲ は同じ判定を与える。短い h の反証も整数 i,j 全体に及ぶ。 -/
theorem double_coset_iff (b w h v : F) (i j : ℤ) :
    let g := b^i * h * w^j
    Modulo ((g*w*g⁻¹)*b^(-2 : ℤ)) b v ↔ Modulo ((h*w*h⁻¹)*b^(-2 : ℤ)) b v := by
  dsimp only
  have eq : (b^i*h*w^j*w*(b^i*h*w^j)⁻¹)*b^(-2 : ℤ) =
      b^i*((h*w*h⁻¹)*b^(-2 : ℤ))*(b^i)⁻¹ := by group
  rw [eq,modulo_conjugate]

/-- PGL₂(F₇) の行列 X=diag(-1,1), Y=(1,1;1,2) による射影直線上の置換。 -/
def detector : F →* Equiv.Perm (Fin 8) := FreeGroup.lift fun i =>
  if i = 0 then Equiv.swap 1 6 * Equiv.swap 2 5 * Equiv.swap 3 4
  else [0,4,2,6].formPerm * [1,3,5,7].formPerm

theorem detector_spec : detector FirstConjugacy.exceptional = 1 ∧
    (detector (pivot 4))^2 = 1 ∧ (detector (x*y))^2 ≠ 1 := by
  refine ⟨Equiv.ext (by decide +kernel),Equiv.ext (by decide +kernel),fun h => ?_⟩
  exact (by decide +kernel : ((detector (x*y))^2) (0 : Fin 8) ≠ 0) (DFunLike.congr_fun h 0)

/-- 以前の33文字の具体例は、g の長さによらず SquareQuestion44 の証人にならない。 -/
theorem exceptional_all (g : F) :
    ¬ Modulo ((g*FirstConjugacy.exceptional*g⁻¹)*(pivot 4)^(-2 : ℤ)) (pivot 4) (x*y) :=
  all_conjugators detector detector_spec.1 detector_spec.2.1
    (FirstConjugacy.separated_by_power detector_spec.2.1 detector_spec.2.2) g

end AK3.E3ReturnQuestion.SquareSearch
