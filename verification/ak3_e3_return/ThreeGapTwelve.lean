import ThreeGapOdd

/-! 長さ12に残る二候補で、共通の第二語に至る実操作列、中央で必要な第二語、
およびその第二語に対する両端それぞれの障害を検査する。 -/
namespace AK3.E3ReturnQuestion.ThreeGapTwelve

open Verify AtomicSemantics Candidate.AK3AtomicInvariants Candidate.AK3TwoMix
open Cyclic13 ThreeFirstMix TwoSidedD MiddleQuotients ThreeGaps PowerFamilies

set_option maxRecDepth 12000

private def sign (p : Bool) : ℤ := if p then 1 else -1
def u (p : Bool) := b5 * r3^(-8 * sign p)
def v (p : Bool) := gapWord 0 (8 * sign p) (sign p)
def required (p : Bool) := (u p)⁻¹ * v p
def shared (p : Bool) := r3^(-sign p) * v p * (u p)⁻¹ * (v p)⁻¹ * u p

/-! 両端から同じ語 B = g V U⁻¹ V⁻¹ U に届く。g = f⁻ᵋ。
U 側では V U⁻¹ V⁻¹ と U を、V 側では V と U⁻¹ V⁻¹ U を順に付ける。 -/
private def flipSecond (p : Bool) : List Move := if p then [.m1] else []
private def appendCompanion (g : F) (m : Move) : List Move :=
  let c := conjugateFirst g.toWord
  c ++ [m] ++ reversePath c

def fromS (p : Bool) : List Move :=
  List.replicate 8 (if p then .m5 else .m4) ++ swapRows ++ flipSecond p ++
    appendCompanion (v p) .m5 ++ [.m4]

/-- 第一語 f を戻しながら、第二語の左に共役した f または f⁻¹ を付ける。 -/
private def prependCopy (g : F) (positive : Bool) : List Move :=
  let c := conjugateFirst g.toWord
  c ++ [.m1,if positive then .m5 else .m4,.m1] ++ reversePath c

private def closeGap (p : Bool) : List Move :=
  if p then prependCopy (x*x) true ++ prependCopy (x*y^3*x) true
  else prependCopy (x*y^(-3:ℤ)*x) false ++ prependCopy (x*y^(-6:ℤ)*x) false

/-- f を第一語に固定して xyʲ を xyʲ⁺¹ にする列を必要な向きで繰り返す。 -/
private def toXY (p : Bool) : List Move :=
  let up : List Move := [.m12,.m12,.m12,.m11,.m1,.m4,.m1,.m10]
  (List.replicate (if p then 6 else 8) (if p then reversePath up else up)).flatten

def toOuter (p : Bool) : List Move :=
  reversePath ([.m4] ++ appendCompanion (u p)⁻¹ .m5) ++ flipSecond p ++ swapRows ++
    closeGap p ++ toXY p ++ shortToOuter

theorem partial_walks (p : Bool) :
    wordRun (fromS p) S = ((u p).toWord,(shared p).toWord) ∧ FirstMixCount (fromS p) = 1 ∧
    wordRun (toOuter p) ((v p).toWord,(shared p).toWord) = outer ∧ FirstMixCount (toOuter p) = 1 := by
  cases p <;> decide +kernel

theorem walk_lengths : ((fromS true).length,(toOuter true).length) = (41,275) ∧
    ((fromS false).length,(toOuter false).length) = (40,302) := by decide +kernel

/-- 二本の片道で共有できた B は中央の ± のいずれにも使えない。必要な D なら正の一手が通る。 -/
theorem middle_step (p : Bool) :
    ¬ Match (u p).toWord (shared p).toWord (v p).toWord ∧
    wordStep .m2 ((u p).toWord,(required p).toWord) = ((v p).toWord,(required p).toWord) := by
  cases p <;> constructor
  all_goals first | (unfold Match; decide +kernel) | decide +kernel

theorem required_lengths : ((required true).toWord.length,(required false).toWord.length) =
    (93,83) := by decide +kernel

private def leftPlus := model
  ([0,1,2,3,4,5,6,7,8] : List (Fin 9)).formPerm
  ([0,1,7,4,5,3,6,8,2] : List (Fin 9)).formPerm

private def leftMinus := model
  (([0,2,8,12,5,7,13] : List (Fin 14)).formPerm * ([1,11,3,10,4,9,6] : List (Fin 14)).formPerm)
  (([0,8,4,1,10,5,13] : List (Fin 14)).formPerm * ([2,9,3,7,6,12,11] : List (Fin 14)).formPerm)

private def rightModel (p : Bool) :=
  let a := ([1,2,6] : List (Fin 7)).formPerm * ([3,4,5] : List (Fin 7)).formPerm
  model (if p then a else a⁻¹) ([0,1,2,3,4,5,6] : List (Fin 7)).formPerm

theorem right_orders (p : Bool) :
    rightModel p (v p) = 1 ∧ orderOf (rightModel p r3) = 2 ∧
      orderOf (rightModel p (required p)) = 7 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  cases p <;> refine ⟨by decide +kernel, ?_, ?_⟩ <;>
    apply orderOf_eq_prime <;> decide +kernel

private theorem incompatible {G : Type*} [Group G] {z w : G} (n : ℕ)
    (hz : z^n = 1) (hw : w^n ≠ 1) : ¬ SignedConj w z := by
  intro h
  obtain ⟨g,h | h⟩ := signed_symm h
  · exact hw (by rw [h,conj_pow,hz]; simp)
  · exact hw (by rw [h,conj_pow,inv_pow,hz]; simp)

private theorem no_prefix {p : Bool} {n : ℕ} (h : F →* Equiv.Perm (Fin n)) (m : ℕ)
    (kill : h (u p) = 1) (hf : h r3^m = 1) (hd : h (required p)^m ≠ 1) :
    ¬ Half S ((u p).toWord,(required p).toWord) := by
  rintro ⟨ms,nmix,arr⟩
  have test := (one_mix_ends h nmix arr).2 (by simpa [project,evalState,FreeGroup.mk_toWord] using kill)
  have rf : FreeGroup.mk S.1 = r3 := by decide +kernel
  apply incompatible m hf hd
  simpa [project,evalState,rf,FreeGroup.mk_toWord] using test

/-- 中央専用の D を使うと、始点からの片道も入口への片道も個別に成立しない。 -/
theorem required_blocks_both (p : Bool) :
    (¬ Half S ((u p).toWord,(required p).toWord)) ∧
    (¬ Half ((v p).toWord,(required p).toWord) outer) := by
  constructor
  · cases p
    · exact no_prefix leftMinus 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact no_prefix leftPlus 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rintro ⟨ms,nmix,arr⟩
    let h := rightModel p
    have kill : h (v p) = 1 := by cases p <;> decide +kernel
    have test := (one_mix_ends h nmix arr).1 (by simpa [project,evalState,FreeGroup.mk_toWord] using kill)
    have rf : FreeGroup.mk outer.1 = r3 := by decide +kernel
    apply incompatible 2 (show h r3^2 = 1 by cases p <;> decide +kernel)
      (show h (required p)^2 ≠ 1 by cases p <;> decide +kernel)
    simpa [project,evalState,rf,FreeGroup.mk_toWord] using test

def blockedResidues : List (ℤ × ℤ × ℤ) := [(0,1,1),(5,6,6),(0,6,6),(2,1,1)]

/-- V 側の7点表現は指数の四つの合同類で、任意の整数 k を一括して除外する。 -/
theorem reverse_excluded (k a b c : ℤ) (res : (a%7,b%7,c%7) ∈ blockedResidues) :
    ¬ Modulo (gapWord a b c) r3 (b5*r3^k) := by
  have exclude (p : Bool) (killed : rightModel p (gapWord a b c) = 1) :
      ¬ Modulo (gapWord a b c) r3 (b5*r3^k) := by
    let h := rightModel p
    have period : h r3^2 = 1 := by cases p <;> decide +kernel
    apply ThreeGapOdd.power_obstruction h 2 killed period
    rw [map_mul,map_zpow,periodic period k]
    change (h b5 * h r3^(k%2))^2 ≠ 1
    have cases : k%2 = 0 ∨ k%2 = 1 := by omega
    rcases cases with z | z <;> rw [z] <;> cases p <;> decide +kernel
  have reduce (p : Bool) : rightModel p (gapWord a b c) =
      rightModel p (gapWord (a%7) (b%7) (c%7)) := by
    have period : rightModel p y^7 = 1 := by cases p <;> decide +kernel
    have rem (z : ℤ) : rightModel p y^z = rightModel p y^(z%7) := periodic period z
    simp only [gapWord,map_mul,map_inv,map_zpow]
    rw [rem a,rem b,rem c]
  simp only [blockedResidues,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at res
  rcases res with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  all_goals first | (apply exclude true; rw [reduce,ha,hb,hc]; decide +kernel)
                  | (apply exclude false; rw [reduce,ha,hb,hc]; decide +kernel)

private theorem short_residues {a b c : ℤ} (len : 3+|a|+|b|+|c| = 12)
    (pinch : 4 ∣ b ∨ 3 ∣ c) (allowed : (a%10,b%10,c%10) ∈ ThreeGapEven.zeroResidues) :
    (a = 0 ∧ b = 8 ∧ c = 1) ∨ (a = 0 ∧ b = -8 ∧ c = -1) := by
  have := le_abs_self a; have := le_abs_self b; have := le_abs_self c
  have := neg_le_abs a; have := neg_le_abs b; have := neg_le_abs c
  simp only [ThreeGapEven.zeroResidues,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at allowed
  rcases allowed with z | z | z | z | z | z | z | z | z | z | z | z <;> omega

private theorem candidates {k a b c : ℤ} (len : 3+|a|+|b|+|c| = 12)
    (h : Conditions (b5*r3^k) (gapWord a b c)) :
    (k = -8 ∧ a = 0 ∧ b = 8 ∧ c = 1) ∨ (k = 8 ∧ a = 0 ∧ b = -8 ∧ c = -1) := by
  obtain ⟨pinch,cross,_⟩ := (conditions_iff k a b c).mp h
  have e := forward_exponent_sum cross
  have parity (z : ℤ) : |z|%2 = z%2 := by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; omega
  have even : k%4 = 0 ∨ k%4 = 2 := by
    have := parity a; have := parity b; have := parity c; omega
  rcases even with hk | hk
  · have shapes := short_residues len pinch (ThreeGapEven.residues_zero hk cross)
    omega
  · have := ThreeGapEven.length_two hk cross; omega

theorem min_length {k a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0)
    (h : Conditions (b5*r3^k) (gapWord a b c)) : 13 ≤ 3+|a|+|b|+|c| := by
  have old := ThreeGapOdd.min_length hb hc h
  by_contra! short
  obtain ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ := candidates (by omega) h
  all_goals exact reverse_excluded _ _ _ _ (by decide +kernel) ((conditions_iff ..).mp h).2.2

end AK3.E3ReturnQuestion.ThreeGapTwelve
