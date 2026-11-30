import ConjugatorLabels
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! E₃ で現れた f の共役を使って、交換子の次の層で積の順序を区別する。 -/
namespace AK3.E3ReturnQuestion.OrderWitness

open Verify AtomicSemantics Candidate.AK3AtomicInvariants AbelianKernelLifts SurvivingPivots
open scoped commutatorElement

/-- E₃ の第二語 b₄ = x c y に現れる共役。 -/
def c : F :=
  let g := x * (y^4)⁻¹
  g * r3 * g⁻¹

theorem endpoint_word : pivot 4 = x * c * y := ConjugatorLabels.endpoint_word

private abbrev H := DihedralGroup 8
/-- x を正八角形の一目盛りの回転、y を鏡映に送る。 -/
def ρ : F →* DihedralGroup 8 := FreeGroup.lift fun i =>
  if i = 0 then DihedralGroup.r 1 else DihedralGroup.sr 0

private def evenIndex : H → Bool
  | .r i | .sr i => i.val % 2 == 0

private def evenSubgroup : Subgroup H where
  carrier := {a | evenIndex a = true}
  one_mem' := by decide +kernel
  mul_mem' := by decide +kernel
  inv_mem' := by decide +kernel

private instance : evenSubgroup.Normal where
  conj_mem := by
    change ∀ a : H, evenIndex a = true → ∀ b : H, evenIndex (b*a*b⁻¹) = true
    decide +kernel

private theorem even_image : K ≤ evenSubgroup.comap ρ := by
  apply Subgroup.normalClosure_le_normal
  exact Set.singleton_subset_iff.mpr (by change evenIndex (ρ r3) = true; decide +kernel)

/-- 偶数の添字をもつ二つの対称変換の交換子は、正八角形の対称群の中心に入る。 -/
private theorem derived_central : D ≤ (Subgroup.center H).comap ρ := by
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  change ρ ⁅a,b⁆ ∈ Subgroup.center H
  rw [map_commutatorElement, Subgroup.mem_center_iff]
  have all : ∀ a b : H, evenIndex a = true → evenIndex b = true →
      ∀ h : H, h * ⁅a,b⁆ = ⁅a,b⁆ * h := by decide +kernel
  exact all _ _ (even_image ha) (even_image hb)

private theorem kills_triples : ⁅D,K⁆ ≤ ρ.ker := by
  apply Subgroup.commutator_le.mpr
  intro a ha b _
  change ρ ⁅a,b⁆ = 1
  rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]
  exact (Subgroup.mem_center_iff.mp (derived_central ha) (ρ b)).symm

/-- 二つの順序の差は [K,K] に属し、[[K,K],K] に属さない。 -/
theorem order_residual :
    (r3*c)/(c*r3) ∈ D ∧ (r3*c)/(c*r3) ∉ ⁅D,K⁆ := by
  have relator_mem : r3 ∈ K := Subgroup.subset_normalClosure (Set.mem_singleton _)
  have conj_mem : c ∈ K := (inferInstance : K.Normal).conj_mem _ relator_mem _
  have eq : (r3*c)/(c*r3) = ⁅r3,c⁆ := by simp [commutatorElement_def,div_eq_mul_inv,mul_assoc]
  rw [eq]
  refine ⟨Subgroup.commutator_mem_commutator relator_mem conj_mem,?_⟩
  have half_turn : ρ ⁅r3,c⁆ = DihedralGroup.r 4 := by decide +kernel
  intro mem
  have vanishes : ρ ⁅r3,c⁆ = 1 := kills_triples mem
  exact (by decide : (DihedralGroup.r 4 : H) ≠ 1) (half_turn.symm.trans vanishes)

/-- この有限像では、第二語に fc の順で掛けると b₄ に着き、cf の順では違う元に着く。 -/
theorem endpoint_products :
    ρ (b5*r3*c) = ρ (pivot 4) ∧
      ρ (b5*c*r3) ≠ ρ (pivot 4) := by decide +kernel

/-- この像で fc を使う四手を再生する。像を取る前の終点も等式で明示する。 -/
theorem four_moves :
    let t := evalState (wordRun [.m4,.m6,.m4,.m7] S)
    t = (r3,b5*r3*(x*r3*x⁻¹)) ∧
      (ρ t.1,ρ t.2) = (ρ (evalState E3).1,ρ (evalState E3).2) := by decide +kernel

/-- 同じ四手の第二語を F/K で見ると、始点側の像が残る。 -/
theorem four_moves_miss_in_B :
    q (evalState (wordRun [.m4,.m6,.m4,.m7] S)).2 ≠
      q (evalState E3).2 := by
  have finish : (evalState E3).2 = pivot 4 := by decide +kernel
  have start : b5 = pivot 5 := by decide +kernel
  have kill : q r3 = 1 := quotientMap_relator r3
  rw [four_moves.1,finish,endpoint_word]
  simpa only [map_mul,kill,mul_one,one_mul,map_inv,mul_inv_cancel,start] using
    (show q (pivot 5) ≠ q (x*c*y) from ConjugatorLabels.start_excludes_label _)

end AK3.E3ReturnQuestion.OrderWitness
