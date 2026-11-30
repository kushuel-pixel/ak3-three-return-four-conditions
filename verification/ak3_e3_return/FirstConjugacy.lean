import EndpointEnumeration

/-! 第一語の共役判定。短い二つの別代表と、この判定を外れる33文字の交換子補正を扱う。 -/
namespace AK3.E3ReturnQuestion.FirstConjugacy

open Verify AtomicSemantics Candidate.AK3AtomicInvariants AbelianKernelLifts
open SurvivingPivots UniformRouteQuestion EndpointEnumeration
open scoped commutatorElement

private def conj (g a : F) := g*a*g⁻¹
private theorem conj_mem {a : F} (h : a ∈ K) (g : F) : conj g a ∈ K :=
  Subgroup.Normal.conj_mem inferInstance _ h _
private theorem f_mem : r3 ∈ K := Subgroup.subset_normalClosure (Set.mem_singleton r3)

/-- 商で一致する第一語が自由群で f の符号付き共役なら、共役する語は K の中に取れる。 -/
theorem signed_iff_kernel_conjugate {a : F} (same : a/r3 ∈ D) :
    SignedConj a r3 ↔ ∃ k ∈ K, a = k*r3*k⁻¹ := by
  let expY : F →* Multiplicative ℤ := FreeGroup.lift fun i =>
    Multiplicative.ofAdd (if i = 0 then 0 else 1)
  have kill : D ≤ expY.ker := Subgroup.commutator_le.mpr fun u _ v _ =>
    show expY ⁅u,v⁆ = 1 by simp [commutatorElement_def]
  have image : expY a = expY r3 := div_eq_one.mp (by rw [← map_div]; exact kill same)
  have expF : (expY r3).toAdd = -1 := by decide +kernel
  constructor
  · rintro ⟨g,h | h⟩
    · have eq : a = g⁻¹*r3*(g⁻¹)⁻¹ := by rw [h]; group
      refine ⟨g⁻¹,?_,eq⟩
      have proj : π a = π r3 := QuotientGroup.eq_iff_div_mem.mpr same
      have label := (ConjugatorLabels.conjugate_eq_iff g⁻¹ 1).mp (by
        rw [← eq,one_mul,inv_one,mul_one]
        exact proj)
      apply (QuotientGroup.eq_one_iff (g⁻¹ : F)).mp
      exact label.trans (map_one q)
    · have neg := congrArg expY h
      simp only [map_mul,map_inv,image] at neg
      have e := congrArg Multiplicative.toAdd neg
      change (expY r3).toAdd = (expY g).toAdd + -(expY r3).toAdd + -(expY g).toAdd at e
      rw [expF] at e
      omega
  · rintro ⟨k,_,rfl⟩
    exact ⟨k⁻¹,Or.inl (by group)⟩

private def k₁ := conj x r3⁻¹
private def k₂ := conj Y r3

def first₁ : Word := (conj k₁ r3).toWord
def first₂ : Word := (conj k₂ r3).toWord

private theorem match_conj {k : F} (hk : k ∈ K) : conj k r3 / r3 ∈ D := by
  change ⁅k,r3⁆ ∈ D
  exact Subgroup.commutator_mem_commutator hk f_mem

theorem first_witnesses : first₁ ≠ first₂ ∧ first₁.length = 21 ∧ first₂.length = 21 ∧
    FreeGroup.mk first₁ / r3 ∈ D ∧ FreeGroup.mk first₂ / r3 ∈ D := by
  simp only [first₁,first₂,FreeGroup.mk_toWord]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
    match_conj (conj_mem (K.inv_mem f_mem) _),match_conj (conj_mem f_mem _)⟩

def route₁ : List Move := [.m9,.m9,.m9,.m7,.m8,.m8,.m8,.m8,.m6]
def route₂ : List Move := [.m9,.m9,.m9,.m6,.m8,.m8,.m8,.m7,.m9]

theorem replay : wordRun route₁ E3 = (first₁,E3.2) ∧ peak route₁ E3 = 32 ∧
    wordRun route₂ E3 = (first₂,E3.2) ∧ peak route₂ E3 = 32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem first_list : firstCandidates 21 = [first₁,f,first₂] := by
  rw [firstCandidates_split 20 (by decide)]
  have x : firstBranch 20 (0,true) = [first₁] := by decide +kernel
  have X : firstBranch 20 (0,false) = [f] := by decide +kernel
  have y : firstBranch 20 (1,true) = [] := by decide +kernel
  have Y : firstBranch 20 (1,false) = [first₂] := by decide +kernel
  rw [x,X,y,Y]
  rfl

/-- 22文字までの照合語を長さの偶奇と辺数で完全に分類する。 -/
theorem classify {w : Word} (red : FreeGroup.IsReduced w) (short : w.length ≤ 22)
    (same : FreeGroup.mk w / FreeGroup.mk f ∈ D) : w = first₁ ∨ w = f ∨ w = first₂ := by
  have parity := ShortEndpoint.same_parity same
  change w.length % 2 = 1 at parity
  have mem := mem_firstCandidates red (by omega : w.length ≤ 21) same
  simpa only [first_list,List.mem_cons,List.not_mem_nil,or_false] using mem

theorem goal_iff_first_length22 : Goal ↔
    ∃ ms : List Move, Matches 1 ms ∧ (wordRun ms S).1.length ≤ 22 := by
  constructor
  · rintro ⟨ms,hit⟩
    exact ⟨ms,(fixed_route_iff ms).mpr hit 1,by rw [hit]; decide⟩
  · rintro ⟨ms,ok,short⟩
    have red : ReducedState S := by constructor <;> apply FreeGroup.IsReduced.of_reduce_eq <;> decide +kernel
    apply FirstCollision.goal_iff_first_signed.mpr
    refine ⟨ms,ok,(signed_iff_kernel_conjugate ok.1).mpr ?_⟩
    change ∃ k ∈ K, FreeGroup.mk (wordRun ms S).1 = k*r3*k⁻¹
    rcases classify (wordRun_reduced ms S red).1 short ok.1 with h | h | h <;> rw [h]
    · exact ⟨k₁,conj_mem (K.inv_mem f_mem) _,FreeGroup.mk_toWord⟩
    · exact ⟨1,K.one_mem,by simp; decide +kernel⟩
    · exact ⟨k₂,conj_mem f_mem _,FreeGroup.mk_toWord⟩

/-- 二つの K 内の共役を交換した分だけ第一語を変える。 -/
private def b := conj (X*Y) r3
private def c := conj X r3⁻¹
def exceptional : F := ⁅b,c⁆ * r3

private def detector : F →* Equiv.Perm (Fin 4) := FreeGroup.lift fun i =>
  if i = 0 then Equiv.swap 2 3 else Equiv.addRight 1

theorem separated_by_power {G : Type*} [Group G] {a b : G} {n : ℕ}
    (zero : a^n = 1) (nonzero : b^n ≠ 1) : ¬ SignedConj a b := by
  rintro ⟨g,h | h⟩ <;> apply nonzero
  · rw [h,conj_pow,zero]; simp
  · rw [h,conj_pow,inv_pow,zero]; simp

private theorem outside_of_square {a : F} (square : detector a ^ 2 = 1) : ¬ SignedConj a r3 := by
  have diff : detector r3 ^ 2 ≠ 1 := fun h =>
    (by decide +kernel : (detector r3 ^ 2) (0 : Fin 4) ≠ 0) (DFunLike.congr_fun h 0)
  rintro ⟨g,h | h⟩ <;> apply separated_by_power square diff
  · exact ⟨detector g,Or.inl (by simpa only [map_mul,map_inv] using congrArg detector h)⟩
  · exact ⟨detector g,Or.inr (by simpa only [map_mul,map_inv] using congrArg detector h)⟩

/-- 第一語は33文字で商では f と一致するが、自由群では f ともその逆元とも共役でない。 -/
theorem exceptional_spec : exceptional.toWord.length = 33 ∧ exceptional / r3 ∈ D ∧
    ¬ SignedConj exceptional r3 := by
  refine ⟨by decide +kernel,?_,outside_of_square (Equiv.ext (by decide +kernel))⟩
  simpa [exceptional,b,c] using Subgroup.commutator_mem_commutator
    (conj_mem f_mem (X*Y)) (conj_mem (K.inv_mem f_mem) X)

private def pivotDetector : F →* Equiv.Perm (Fin 8) := FreeGroup.lift fun i =>
  if i = 0 then Equiv.swap 0 5 * Equiv.swap 5 2 * Equiv.swap 1 4 * Equiv.swap 4 6
  else Equiv.addRight 1

/-- この33文字の例は b₄ を消した商でも f と符号付き共役にならない。 -/
theorem exceptional_fails_pivot : ¬ MiddleQuotients.Modulo (pivot 4) exceptional r3 := by
  have ker : pivotDetector (pivot 4) = 1 := Equiv.ext (by decide +kernel)
  have zero : pivotDetector exceptional ^ 6 = 1 := Equiv.ext (by decide +kernel)
  have nonzero : pivotDetector r3 ^ 6 ≠ 1 := fun h =>
    (by decide +kernel : (pivotDetector r3 ^ 6) (0 : Fin 8) ≠ 0) (DFunLike.congr_fun h 0)
  exact fun h => separated_by_power zero nonzero (PrimitiveSlice.relator_image pivotDetector ker h)

-- b₄ を消すと次の二つの共役語は同じになる。
private def g₁ := X * Y^3 * x
private def g₂ := X * y * x^2 * Y^4
private def correction : F := ⁅conj g₁ r3,conj g₂ r3⁆
def returnable : WordState := ((correction*r3).toWord,E3.2)

private theorem pivot_eq : quotientMap (pivot 4) (correction*r3) = quotientMap (pivot 4) r3 := by
  let φ := quotientMap (pivot 4)
  have rot : g₁⁻¹*g₂ = (x^2*Y^4)⁻¹ * pivot 4 * (x^2*Y^4) := by decide +kernel
  have label : φ g₁ = φ g₂ := by
    apply inv_mul_eq_one.mp
    rw [← map_inv,← map_mul,rot]
    simp only [map_mul,map_inv,show φ (pivot 4) = 1 from quotientMap_relator _,mul_one,inv_mul_cancel]
  change φ (correction*r3) = φ r3
  simp only [correction,map_mul,map_commutatorElement,conj,map_inv,label,commutatorElement_self,one_mul]

/-- 自由群での第一語の非共役は帰還自体を妨げるとは限らない。
この高さ60の例は商で一致し、E₃ から到達でき、E₃ へも戻れる。 -/
theorem returnable_spec : height returnable = 60 ∧ (evalState returnable).1 / r3 ∈ D ∧
    ¬ SignedConj (evalState returnable).1 r3 ∧ Reaches E3 returnable ∧ Reaches returnable E3 := by
  have left : (evalState returnable).1 = correction*r3 := by
    change FreeGroup.mk (correction*r3).toWord = _
    exact FreeGroup.mk_toWord
  have target : evalState E3 = (r3,pivot 4) := by decide +kernel
  have actual : evalState returnable = (correction*r3,pivot 4) := Prod.ext left
    (show (evalState E3).2 = pivot 4 from congrArg Prod.snd target)
  have start : ReducedState E3 := by constructor <;> apply FreeGroup.IsReduced.of_reduce_eq <;> decide +kernel
  have stop : ReducedState returnable := ⟨FreeGroup.isReduced_toWord (x := correction*r3),start.2⟩
  have replace {a b : F} (same : quotientMap (pivot 4) a = quotientMap (pivot 4) b) :
      UnrestrictedPaths.Chain (a,pivot 4) (b,pivot 4) := by
    have m : MiddleQuotients.Modulo (pivot 4) a b := by
      unfold MiddleQuotients.Modulo
      rw [same]
      exact signed_refl _
    exact (Relation.ReflTransGen.single (UnrestrictedPaths.Link.next m)).tail (.next (signed_refl _))
  rw [left,UnrestrictedPaths.reaches_iff_chain start stop,UnrestrictedPaths.reaches_iff_chain stop start,
    target,actual]
  refine ⟨by decide +kernel,?_,outside_of_square (Equiv.ext (by decide +kernel)),
    replace pivot_eq.symm, replace pivot_eq⟩
  simpa [correction] using Subgroup.commutator_mem_commutator (conj_mem f_mem g₁) (conj_mem f_mem g₂)

end AK3.E3ReturnQuestion.FirstConjugacy
