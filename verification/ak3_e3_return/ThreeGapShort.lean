import ThreeGaps

/-! E₃ 側で x が3回現れる巡回簡約語のうち、長さ9以下の全候補を有限置換で検査する。
範囲の内訳と各反証は Lean のカーネルで計算する。 -/
namespace AK3.E3ReturnQuestion.ThreeGapShort

set_option maxRecDepth 12000

open Verify AtomicSemantics Candidate.AK3AtomicInvariants MiddleQuotients PrimitiveSlice ThreeGaps

private abbrev exactOrder {G : Type*} [Group G] (n : ℕ) (g : G) :=
  g^n = 1 ∧ ∀ j : Fin n, j.val ≠ 0 → g^j.val ≠ 1

private theorem same_order {G : Type*} [Group G] {u v : G} {n : ℕ} (h : SignedConj u v)
    (hu : exactOrder n u) : exactOrder n v := by
  obtain ⟨c,e | e⟩ := h
  · simpa [e,exactOrder,conj_pow,mul_inv_eq_one] using hu
  · simpa [e,exactOrder,conj_pow,inv_pow,mul_inv_eq_one] using hu

private structure Witness where
  degree : ℕ
  h : F →* Equiv.Perm (Fin degree)
  n : ℕ
  f_order : exactOrder n (h r3)

private def witness (d n : ℕ) (u v : Equiv.Perm (Fin d))
    (cert : exactOrder n (PowerFamilies.model u v r3)) : Witness :=
  ⟨d,PowerFamilies.model u v,n,cert⟩

def nineOrderThree := PowerFamilies.model
    (([3,4,5] : List (Fin 9)).formPerm * ([6,7,8] : List (Fin 9)).formPerm)
    (([0,1,3,2,6] : List (Fin 9)).formPerm * ([4,5] : List (Fin 9)).formPerm * ([7,8] : List (Fin 9)).formPerm)

def eightOrderThree := PowerFamilies.model
    (([0,1] : List (Fin 8)).formPerm * ([2,3,4,5,6,7] : List (Fin 8)).formPerm)
    (([0,2,7] : List (Fin 8)).formPerm * ([1,5,4] : List (Fin 8)).formPerm)

def tenOrderFour := PowerFamilies.model
    (([1,2] : List (Fin 10)).formPerm * ([3,4,5,6,7,8,9] : List (Fin 10)).formPerm)
    (([0,3,7,5,6,2,8,4] : List (Fin 10)).formPerm)

def sevenOrderFour := PowerFamilies.model
    (([0,1,2,3,4,5,6] : List (Fin 7)).formPerm)
    (([1,5,3,4] : List (Fin 7)).formPerm * ([2,6] : List (Fin 7)).formPerm)

private def certificates : List Witness := [
  witness 9 2
    (([1,2,3,4,5,6,7,8] : List (Fin 9)).formPerm)
    (([0,1,6,3,2,8] : List (Fin 9)).formPerm * ([4,5,7] : List (Fin 9)).formPerm) (by decide +kernel),
  ⟨9,nineOrderThree,3,by decide +kernel⟩,
  witness 18 3
    (([0,16,17] : List (Fin 18)).formPerm * ([1,8,15] : List (Fin 18)).formPerm * ([2,11,7] : List (Fin 18)).formPerm * ([3,4,10] : List (Fin 18)).formPerm * ([5,14,9] : List (Fin 18)).formPerm * ([6,12,13] : List (Fin 18)).formPerm)
    (([1,16,11,10,12,15,3,13,9,17,8,4,14,2,5,7,6] : List (Fin 18)).formPerm) (by decide +kernel),
  ⟨8,eightOrderThree,3,by decide +kernel⟩,
  witness 8 15
    (([1,2,3,4,5,6,7] : List (Fin 8)).formPerm)
    (([0,1,3,2,7,6,5] : List (Fin 8)).formPerm) (by decide +kernel),
  witness 14 12
    (([0,5,9,12,3,8,13] : List (Fin 14)).formPerm * ([1,2,11,4,10,6,7] : List (Fin 14)).formPerm)
    (([0,5,3,11,8,2,6,10,4,1,9,7,12,13] : List (Fin 14)).formPerm) (by decide +kernel),
  ⟨10,tenOrderFour,4,by decide +kernel⟩,
  ⟨7,sevenOrderFour,4,by decide +kernel⟩,
  witness 20 20
    (([0,2,12,9,1,17,8,10,19] : List (Fin 20)).formPerm * ([3,11,18,7,13,6,5,4,16] : List (Fin 20)).formPerm)
    (([0,13,7,11,10,5,12,4,9,18,19,8,17,3,14,2,16,15] : List (Fin 20)).formPerm) (by decide +kernel)]

private def rejects (w : Witness) (k a b c : ℤ) : Bool :=
  let u := w.h b5 * (w.h r3)^k
  let v := w.h x * (w.h y)^a * w.h x * (w.h y)^b * (w.h x)⁻¹ * (w.h y)^c
  decide ((u = 1 ∧ ¬ exactOrder w.n v) ∨ (v = 1 ∧ ¬ exactOrder w.n u))

private theorem sound {k a b c : ℤ} (w : Witness)
    (h : Conditions (b5*r3^k) (gapWord a b c)) : rejects w k a b c = false := by
  have cross := ((conditions_iff k a b c).mp h).2
  unfold rejects
  apply decide_eq_false
  simp only [← map_zpow,← map_inv,← map_mul]
  rintro (⟨killed,fail⟩ | ⟨killed,fail⟩)
  · exact fail (same_order (relator_image w.h killed cross.1) w.f_order)
  · exact fail (same_order (relator_image w.h killed cross.2) w.f_order)

private def gap (i : Fin 13) : ℤ := (i.val : ℤ) - 6
private def index (z : ℤ) (h : |z| ≤ 6) : Fin 13 :=
  ⟨(z+6).toNat,by have := abs_le.mp h; omega⟩
private theorem index_spec (z : ℤ) (h : |z| ≤ 6) : gap (index z h) = z := by
  have := abs_le.mp h
  dsimp [gap,index]
  omega

private def eligible (a b c : ℤ) : Prop :=
  b ≠ 0 ∧ c ≠ 0 ∧ (4 ∣ b ∨ 3 ∣ c) ∧ |a|+|b|+|c| ≤ 6

private instance (a b c : ℤ) : Decidable (eligible a b c) := by unfold eligible; infer_instance

set_option maxHeartbeats 2000000 in
private theorem coverage : ∀ i j l : Fin 13, ∀ sign : Bool,
    let a := gap i
    let b := gap j
    let c := gap l
    let k := (if sign then 1 else -1) - a - b - c
    eligible a b c → certificates.any (fun w => rejects w k a b c) = true := by
  intro i
  fin_cases i <;> decide +kernel

/-- x,x,X の並びが巡回簡約したまま残る経路では V の長さは10以上。 -/
theorem min_length {k a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0)
    (h : Conditions (b5*r3^k) (gapWord a b c)) : 10 ≤ 3 + |a|+|b|+|c| := by
  by_contra! short
  have ha0 := abs_nonneg a
  have hb0 := abs_nonneg b
  have hc0 := abs_nonneg c
  have ha6 : |a| ≤ 6 := by omega
  have hb6 : |b| ≤ 6 := by omega
  have hc6 : |c| ≤ 6 := by omega
  have good : eligible a b c := ⟨hb,hc,((conditions_iff k a b c).mp h).1,by omega⟩
  have test (sign : Bool) := coverage (index a ha6) (index b hb6) (index c hc6) sign
  simp only [index_spec] at test
  have checked : certificates.any (fun w => rejects w k a b c) = true := by
    rcases exponent_sum h with pos | neg
    · simpa [show (1:ℤ)-a-b-c = k by omega] using test true good
    · simpa [show (-1:ℤ)-a-b-c = k by omega] using test false good
  obtain ⟨w,_,bad⟩ := List.any_eq_true.mp checked
  exact Bool.noConfusion ((sound w h).symm.trans bad)

end AK3.E3ReturnQuestion.ThreeGapShort
