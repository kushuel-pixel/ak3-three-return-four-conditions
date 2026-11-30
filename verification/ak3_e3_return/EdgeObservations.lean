import AbelianKernelLifts
import Mathlib.GroupTheory.SemidirectProduct

/-! f が自明に作用する置換表現から、F/[K,K] 上の歩道の辺重みを得る。 -/
namespace AK3.E3ReturnQuestion.EdgeObservations

open Verify AtomicSemantics Candidate.AK3AtomicInvariants AbelianKernelLifts
open scoped commutatorElement

variable {Site : Type}
abbrev Weight (Site : Type) := Fin 2 → Site → ℤ
private abbrev Values (Site : Type) := Site → Multiplicative ℤ
variable (forward : Fin 2 → Equiv.Perm Site)

private def shift : Equiv.Perm Site →* MulAut (Values Site) where
  toFun g :=
    { toFun := fun v z => v (g⁻¹ z), invFun := fun v z => v (g z),
      left_inv := by intro v; funext z; simp
      right_inv := by intro v; funext z; simp
      map_mul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

private abbrev W := (Values Site) ⋊[shift] Equiv.Perm Site
private def gen (a : Weight Site) (i : Fin 2) : W (Site := Site) := ⟨fun z => Multiplicative.ofAdd (a i z), (forward i)⁻¹⟩
private def ρ (a : Weight Site) : F →* W (Site := Site) := FreeGroup.lift (gen forward a)
def base : F →* Equiv.Perm Site := FreeGroup.lift fun i => (forward i)⁻¹

private theorem projection (a : Weight Site) : SemidirectProduct.rightHom.comp (ρ forward a) = base forward :=
  FreeGroup.ext_hom _ _ (by intro i; simp [ρ,base,gen])

private theorem kills (rel : base forward r3 = 1) (a : Weight Site) : D ≤ (ρ forward a).ker := by
  have inside : K ≤ (base forward).ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr
      rel)
  have pure {k : F} (hk : k ∈ K) : ρ forward a k = SemidirectProduct.inl (ρ forward a k).left := by
    apply SemidirectProduct.ext
    · rfl
    · exact (DFunLike.congr_fun (projection forward a) k).trans (inside hk)
  apply Subgroup.commutator_le.mpr
  intro u hu v hv
  change ρ forward a ⁅u,v⁆ = 1
  rw [map_commutatorElement,pure hu,pure hv,← map_commutatorElement]
  simp [commutatorElement_def]

def next (l : Letter) (z : Site) : Site :=
  if l.2 then forward l.1 z else (forward l.1)⁻¹ z

def cost (a : Weight Site) (l : Letter) (z : Site) : ℤ :=
  if l.2 then a l.1 z else -a l.1 (next forward l z)

def score (a : Weight Site) (w : Word) (z : Site) := ((ρ forward a (FreeGroup.mk w)).left z).toAdd
def finish (w : Word) (z : Site) := (base forward (FreeGroup.mk w))⁻¹ z

theorem score_cons (a : Weight Site) (l : Letter) (w : Word) (z : Site) :
    score forward a (l::w) z = cost forward a l z + score forward a w (next forward l z) := by
  have splitWord : ρ forward a (FreeGroup.mk (l::w)) =
      (cond l.2 (gen forward a l.1) (gen forward a l.1)⁻¹) * ρ forward a (FreeGroup.mk w) := by simp [ρ,FreeGroup.lift_mk]
  unfold score
  rw [splitWord]
  obtain ⟨i,s⟩ := l
  cases s <;> rfl

theorem finish_cons (l : Letter) (w : Word) (z : Site) :
    finish forward (l::w) z = finish forward w (next forward l z) := by
  obtain ⟨i,s⟩ := l
  cases s <;> simp [finish,next,base,FreeGroup.lift_mk]

theorem observations (rel : base forward r3 = 1) (a : Weight Site) (z : Site) {w t : Word}
    (same : FreeGroup.mk w / FreeGroup.mk t ∈ D) :
    score forward a w z = score forward a t z ∧ finish forward w z = finish forward t z := by
  have eq : ρ forward a (FreeGroup.mk w) = ρ forward a (FreeGroup.mk t) := by
    apply div_eq_one.mp
    rw [← map_div]
    exact kills forward rel a same
  refine ⟨congrArg (fun v : W (Site := Site) => (v.left z).toAdd) eq,?_⟩
  have pos (u : Word) : (ρ forward a (FreeGroup.mk u)).right = base forward (FreeGroup.mk u) :=
    DFunLike.congr_fun (projection forward a) _
  unfold finish
  rw [← pos w,← pos t,eq]

@[simp] theorem score_nil (a : Weight Site) (z : Site) : score forward a [] z = 0 := by
  simp [score,ρ,FreeGroup.lift_mk]

@[simp] theorem finish_nil (z : Site) : finish forward [] z = z := by
  simp [finish,base,FreeGroup.lift_mk]

end AK3.E3ReturnQuestion.EdgeObservations
