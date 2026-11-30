import SquareSearch

/-! 7個のブロックに対する g の作用だけで、商で f と一致する任意の第一語を除外する。 -/
namespace AK3.E3ReturnQuestion.SquareResidue

open Verify AtomicSemantics Candidate.AK3AtomicInvariants
open MiddleQuotients SurvivingPivots AbelianKernelLifts
open scoped commutatorElement

private abbrev I := Fin 7
private abbrev Point := I × I

private def flip : Equiv.Perm I := Equiv.neg I
private def turn : Equiv.Perm I := Equiv.addRight 1

/-- x は i ↦ -i、y は i ↦ i+1 として作用する。 -/
def label : F →* Equiv.Perm (Fin 7) := FreeGroup.lift fun i => if i = 0 then flip else turn

private def representatives (j : Fin 14) : F :=
  if j.val < 7 then y^(j.val % 7) else y^(j.val % 7) * x

/-- ラベルの像は正七角形の14個の回転・反射で尽きる。 -/
theorem label_range : Function.Injective (fun j => label (representatives j)) ∧
    ∀ g, ∃ j, label g = label (representatives j) := by
  constructor
  · change ∀ i j : Fin 14, label (representatives i) = label (representatives j) → i = j
    decide +kernel
  · intro g
    induction g using FreeGroup.induction_on with
    | one => exact ⟨0, Equiv.ext (by decide +kernel)⟩
    | of k => fin_cases k <;> decide +kernel
    | inv_of k _ => fin_cases k <;> decide +kernel
    | mul g h hg hh =>
      obtain ⟨i,hi⟩ := hg
      obtain ⟨j,hj⟩ := hh
      rw [map_mul,hi,hj]
      exact (by decide +kernel : ∀ a b : Fin 14, ∃ c : Fin 14,
        label (representatives a) * label (representatives b) = label (representatives c)) i j

private def skew (s : Equiv.Perm I) (a : I → I) : Equiv.Perm Point where
  toFun z := (s z.1, z.2 + a z.1)
  invFun z := (s.symm z.1, z.2 - a (s.symm z.1))
  left_inv z := by simp
  right_inv z := by simp

private def offset : I → I := ![4,4,5,5,2,1,0]

private def ρ : F →* Equiv.Perm Point := FreeGroup.lift fun i =>
  if i = 0 then skew flip (fun j => offset (-j)) else skew turn (fun _ => 0)

private theorem shape (g : F) : ∃ a : I → I, ∀ i j : I, ρ g (i,j) = (label g i,j+a i) := by
  induction g using FreeGroup.induction_on with
  | one => exact ⟨fun _ => 0, by simp⟩
  | of k =>
    fin_cases k
    · exact ⟨fun j => offset (-j), by decide +kernel⟩
    · exact ⟨fun _ => 0, by decide +kernel⟩
  | inv_of k _ =>
    fin_cases k
    · exact ⟨fun j => -offset j, by decide +kernel⟩
    · exact ⟨fun _ => 0, by decide +kernel⟩
  | mul g h hg hh =>
    obtain ⟨a,ha⟩ := hg
    obtain ⟨b,hb⟩ := hh
    exact ⟨fun i => b i + a (label h i),fun i j => by
      simp only [map_mul,Equiv.Perm.mul_apply,hb,ha,add_assoc]⟩

private theorem equal_image {w : F} (hw : w/r3 ∈ D) : ρ w = ρ r3 := by
  have base : K ≤ label.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro u (rfl : u = r3)
    exact Equiv.ext (by decide +kernel)
  have kill : D ≤ ρ.ker := by
    apply Subgroup.commutator_le.mpr
    intro u hu v hv
    have eu : label u = 1 := base hu
    have ev : label v = 1 := base hv
    obtain ⟨a,ha⟩ := shape u
    obtain ⟨b,hb⟩ := shape v
    have commute : ρ u * ρ v = ρ v * ρ u := Equiv.ext fun ⟨i,j⟩ => by
      simp only [Equiv.Perm.mul_apply,ha,hb,eu,ev,Equiv.Perm.one_apply]
      rw [add_right_comm]
    change ρ ⁅u,v⁆ = 1
    simp only [commutatorElement_def,map_mul,map_inv,commute]
    group
  exact div_eq_one.mp (by rw [← map_div]; exact kill hw)

private theorem apart_of_fixed {A : Type*} {b c : Equiv.Perm A}
    (free : ∀ z, (b^2) z ≠ z) {t : A} (fix : (c^2) t = t) : ¬ SignedConj b c := by
  rintro ⟨h,eq | eq⟩
  · rw [eq,conj_pow] at fix
    exact free (h⁻¹ t) (h.injective (by
      simpa only [Equiv.Perm.mul_apply,Equiv.Perm.inv_def,Equiv.apply_symm_apply] using fix))
  · rw [eq,conj_pow,inv_pow] at fix
    have fixedInv : (b^2)⁻¹ (h⁻¹ t) = h⁻¹ t := h.injective (by
      simpa only [Equiv.Perm.mul_apply,Equiv.Perm.inv_def,Equiv.apply_symm_apply] using fix)
    apply free (h⁻¹ t)
    calc
      _ = (b^2) ((b^2)⁻¹ (h⁻¹ t)) := congrArg (fun z : A => (b^2) z) fixedInv.symm
      _ = h⁻¹ t := (b^2 : Equiv.Perm A).apply_symm_apply _

private theorem apart : ¬ SignedConj (ρ (pivot 4)) (ρ (x*y)) :=
  apart_of_fixed (by decide +kernel) (t := ((2,0) : Point)) (by decide +kernel)

/-- g が二つの指定した作用のどちらかなら、w の長さも g の長さも自由。 -/
theorem exclude {w g : F} (hw : w/r3 ∈ D)
    (hg : label g = label x ∨ label g = label y⁻¹) :
    ¬ Modulo ((g*w*g⁻¹)*(pivot 4)^(-2 : ℤ)) (pivot 4) (x*y) := by
  apply SquareSearch.image_obstruction ρ _ apart
  rw [equal_image hw]
  suffices eq : ρ g * ρ r3 = ρ (pivot 4)^2 * ρ g by rw [eq]; group
  obtain ⟨a,ha⟩ := shape g
  let fShift : I → I := fun i => (ρ r3 (i,0)).2
  let bShift : I → I := fun i => ((ρ (pivot 4)^2) (i,0)).2
  have fAct : ∀ i j, ρ r3 (i,j) = (i,j+fShift i) := by decide +kernel
  have bAct : ∀ i j, (ρ (pivot 4)^2) (i,j) = (i,j+bShift i) := by decide +kernel
  have same : ∀ i, fShift i = bShift (label g i) := by
    rcases hg with h | h <;> rw [h] <;> decide +kernel
  apply Equiv.ext
  rintro ⟨i,j⟩
  simp only [Equiv.Perm.mul_apply,fAct,ha,bAct,same,add_right_comm j]

/-- 具体的な無限族 g = y^(7n-1)。 -/
theorem exclude_powers {w : F} (hw : w/r3 ∈ D) (n : ℤ) :
    let g := y^(7*n-1)
    ¬ Modulo ((g*w*g⁻¹)*(pivot 4)^(-2 : ℤ)) (pivot 4) (x*y) := by
  apply exclude hw (Or.inr ?_)
  have period : (label y)^(7 : ℤ) = 1 := Equiv.ext (by decide +kernel)
  rw [map_zpow,zpow_sub,zpow_mul,period,one_zpow,zpow_one,map_inv,one_mul]

end AK3.E3ReturnQuestion.SquareResidue
