import ShortEndpoint

/-! 高さ30で現れる二つの終点と、第一語が f の共役なら適用できる帰還条件。 -/
namespace AK3.E3ReturnQuestion.FirstCollision

open Verify AtomicSemantics Candidate.AK3AtomicInvariants
open MiddleQuotients UnrestrictedPaths AbelianKernelLifts UniformRouteQuestion SurvivingPivots
open scoped commutatorElement

/-- 第一語が自由群で f と符号付き共役、第二語が f を消した商で b₄ と符号付き共役なら、
元の14操作で E₃ に着く。二つの共役の証人は別々に取れる。 -/
theorem return_of_signed {s : WordState} (red : ReducedState s)
    (left : SignedConj (evalState s).1 r3) (right : Modulo r3 (evalState s).2 (pivot 4)) :
    Reaches s E3 := by
  have target : evalState E3 = (r3,pivot 4) := by decide +kernel
  apply (reaches_iff_chain red (by constructor <;> apply FreeGroup.IsReduced.of_reduce_eq <;> decide +kernel)).mpr
  rw [target]
  have first : Modulo (evalState s).2 (evalState s).1 r3 := by
    obtain ⟨g,h | h⟩ := left
    · exact ⟨_,Or.inl (by simpa only [map_mul,map_inv] using congrArg (quotientMap (evalState s).2) h)⟩
    · exact ⟨_,Or.inr (by simpa only [map_mul,map_inv] using congrArg (quotientMap (evalState s).2) h)⟩
  exact (Relation.ReflTransGen.single (Link.next first)).tail (.next right)

/-- F/[K,K] で一致した終点では、第一語が f と符号付き共役なら、第二語の長さは自由。 -/
theorem goal_iff_first_signed : Goal ↔ ∃ ms : List Move, Matches 1 ms ∧
    SignedConj (evalState (wordRun ms S)).1 r3 := by
  constructor
  · rintro ⟨ms,hit⟩
    exact ⟨ms,(fixed_route_iff ms).mpr hit 1,hit ▸ signed_refl _⟩
  · rintro ⟨ms,ok,first⟩
    let s := wordRun ms S
    have redS : ReducedState S := by constructor <;> apply FreeGroup.IsReduced.of_reduce_eq <;> decide +kernel
    have same : q (evalState s).2 = q (pivot 4) :=
      QuotientGroup.eq_iff_div_mem.mpr ((Subgroup.commutator_le_left K K) ok.2)
    have last := return_of_signed (wordRun_reduced ms S redS) first
      (show Modulo r3 (evalState s).2 (pivot 4) by simpa only [Modulo,← same] using signed_refl (q (evalState s).2))
    apply goal_iff_chain.mpr
    exact ((reaches_iff_chain redS (wordRun_reduced ms S redS)).mp ⟨ms,rfl⟩).trans
      ((reaches_iff_chain (wordRun_reduced ms S redS)
        (by constructor <;> apply FreeGroup.IsReduced.of_reduce_eq <;> decide +kernel)).mp last)

private def a : F := (x*(x*Y^4)) * r3 * (x*(x*Y^4))⁻¹
private def turn : F := x * y^4 * X
private def loop₁ : F := x * y * (X * Y^3 * x) * turn * X
private def loop₂ : F := Y^3 * x * y * turn * X

private theorem loop_mem : loop₁ ∈ K ∧ loop₂ ∈ K := by
  have pos : (q x)⁻¹ * (q y)^3 * q x = (q y)^4 := by simpa using ThreeGaps.transport 1
  have neg : (q x)⁻¹ * ((q y)⁻¹)^3 * q x = ((q y)⁻¹)^4 := by
    simpa only [mul_inv_rev,inv_inv,inv_pow,mul_assoc] using congrArg Inv.inv pos
  have t : q turn = (q y)^3 := by
    simp only [turn,X,map_mul,map_inv,map_pow,← pos]
    group
  constructor <;> apply (QuotientGroup.eq_one_iff _).mp
  · change q loop₁ = 1
    simp only [loop₁,X,Y,map_mul,map_pow,map_inv,neg,t]
    group
  · change q loop₂ = 1
    simp only [loop₂,X,Y,map_mul,map_pow,map_inv,t]
    rw [show (q y)⁻¹ ^ 3 * q x * q y * q y ^ 3 * (q x)⁻¹ =
      (q y)⁻¹ ^ 3 * (q x * (q y)^4 * (q x)⁻¹) by group, ← pos]
    group

private def variant (b : F) : WordState := (f,(b*a*b⁻¹*(x*y)).toWord)

def landing₁ := variant loop₁
def landing₂ := variant loop₂

/-- 第一語を固定したまま E₃ から二つの終点へ至る具体的な操作列。 -/
def route₁ : List Move :=
  [.m10,.m12,.m12,.m12,.m11,.m4,.m11,.m5,.m10,.m5,.m11,.m4,.m10,.m10,.m13,.m13,.m13,.m11]

def route₂ : List Move :=
  [.m1,.m12,.m12,.m12,.m11,.m4,.m10,.m12,.m12,.m5,.m10,.m13,.m13,.m13,.m11,.m13,.m1]

theorem replay : (route₁.length = 18 ∧ wordRun route₁ E3 = landing₁ ∧ peak route₁ E3 = 30) ∧
    (route₂.length = 17 ∧ wordRun route₂ E3 = landing₂ ∧ peak route₂ E3 = 30) := by decide +kernel

private theorem collision (b : F) (hb : b ∈ K) :
    (evalState (variant b)).2 / (evalState E3).2 ∈ D := by
  have ha : a ∈ K := Subgroup.Normal.conj_mem inferInstance _ (Subgroup.subset_normalClosure
    (Set.mem_singleton r3)) _
  have target : (evalState E3).2 = a*(x*y) := by decide +kernel
  change FreeGroup.mk (b*a*b⁻¹*(x*y)).toWord / _ ∈ D
  rw [FreeGroup.mk_toWord,target,show b*a*b⁻¹*(x*y)/(a*(x*y)) = ⁅b,a⁆ by
    simp [commutatorElement_def,div_eq_mul_inv,mul_assoc]]
  exact Subgroup.commutator_mem_commutator hb ha

/-- 相異なる二つの簡約語対が高さ30で同じ像を持つ。どちらからも E₃ に帰還できる。 -/
theorem two_landings : landing₁ ≠ landing₂ ∧
    ∀ s ∈ [landing₁,landing₂], ReducedState s ∧ height s = 30 ∧ s.1 = f ∧ s ≠ E3 ∧
      (evalState s).2 / (evalState E3).2 ∈ D ∧ Reaches s E3 := by
  refine ⟨by decide +kernel,?_⟩
  intro s hs
  have h : s = landing₁ ∨ s = landing₂ := by simpa using hs
  have residual : (evalState s).2 / (evalState E3).2 ∈ D := by
    rcases h with rfl | rfl
    · exact collision _ loop_mem.1
    · exact collision _ loop_mem.2
  obtain ⟨red,high,first,other⟩ : ReducedState s ∧ height s = 30 ∧ s.1 = f ∧ s ≠ E3 := by
    rcases h with rfl | rfl <;> refine ⟨⟨?_,?_⟩,?_,rfl,?_⟩ <;>
      first | apply FreeGroup.IsReduced.of_reduce_eq; decide +kernel | decide +kernel
  refine ⟨red,high,first,other,residual,return_of_signed red ?_ ?_⟩
  · change SignedConj (FreeGroup.mk s.1) _
    rw [first]
    exact signed_refl _
  · have eq : q (evalState s).2 = q (pivot 4) :=
      QuotientGroup.eq_iff_div_mem.mpr ((Subgroup.commutator_le_left K K) residual)
    change SignedConj (q _) (q _)
    rw [eq]
    exact signed_refl _

end AK3.E3ReturnQuestion.FirstCollision
