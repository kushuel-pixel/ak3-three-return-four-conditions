import ThreeGapEven

/-! 奇数 k の中央候補。U を消す有限表現で V の位数と固定点を調べ、
指数和の符号を決定し、長さ11の全候補を除外する。 -/
namespace AK3.E3ReturnQuestion.ThreeGapOdd

open Verify AtomicSemantics Candidate.AK3AtomicInvariants
open MiddleQuotients PrimitiveSlice PowerFamilies ThreeGaps
open ThreeGapShort (sevenOrderFour tenOrderFour nineOrderThree eightOrderThree)
open ThreeGapEven (gapImage residue residue_val signed_gap_image)

private theorem moved_points {d : ℕ} {u v : Equiv.Perm (Fin d)} (h : SignedConj u v) :
    v.support.card = u.support.card := by
  obtain ⟨g,h | h⟩ := h <;> simp [h]

private theorem seven_table : ∀ i j l : Fin 4,
    (i.val : ℤ)%2 = 0 → (j.val : ℤ)%2 = 1 → (l.val : ℤ)%2 = 1 →
    powerTest 2 (gapImage sevenOrderFour i j l) →
    (i.val : ℤ) = 0 ∧ (((j.val : ℤ) = 1 ∧ (l.val : ℤ) = 3) ∨
                         ((j.val : ℤ) = 3 ∧ (l.val : ℤ) = 1)) := by decide +kernel

private theorem ten_table : ∀ i j l : Fin 8,
    (i.val : ℤ)%2 = 0 → (j.val : ℤ)%2 = 1 → (l.val : ℤ)%2 = 1 →
    let v := gapImage tenOrderFour i j l
    powerTest 2 v → v.support.card = 10 →
    ((i.val : ℤ) = 0 ∧ (j.val : ℤ) = 3 ∧ (l.val : ℤ) = 5) ∨
    ((i.val : ℤ) = 6 ∧ (j.val : ℤ) = 1 ∧ (l.val : ℤ) = 7) := by
  intro i
  fin_cases i <;> decide +kernel

/-- 位数4でも固定点で区別できる二組の剰余。f は10点全てを動かす。 -/
theorem fixed_point_test :
    (tenOrderFour r3).support.card = 10 ∧
    powerTest 2 (gapImage tenOrderFour 4 1 1) ∧ (gapImage tenOrderFour 4 1 1).support.card = 8 ∧
    powerTest 2 (gapImage tenOrderFour 4 5 3) ∧ (gapImage tenOrderFour 4 5 3).support.card = 8 := by
  decide +kernel

def OddProfile (k a b c : ℤ) : Prop :=
  (k%4 = 1 ∧ a%4 = 0 ∧ ((b%4 = 1 ∧ c%4 = 3) ∨ (b%4 = 3 ∧ c%4 = 1)) ∧ k+a+b+c = 1) ∨
  (k%8 = 3 ∧ a%8 = 6 ∧ b%8 = 1 ∧ c%8 = 7 ∧ k+a+b+c = 1) ∨
  (k%8 = 7 ∧ a%8 = 0 ∧ b%8 = 3 ∧ c%8 = 5 ∧ k+a+b+c = -1)

private instance (k a b c : ℤ) : Decidable (OddProfile k a b c) := by
  unfold OddProfile
  infer_instance

/-- 語長に依存しない奇数枝の必要条件。片側の共役条件と入口の整除条件を使う。 -/
theorem odd_profile {k a b c : ℤ} (odd : k%2 = 1) (pinch : 4 ∣ b ∨ 3 ∣ c)
    (cross : Modulo (b5*r3^k) r3 (gapWord a b c)) : OddProfile k a b c := by
  have old := forward_odd_residues pinch cross odd
  have sign := forward_exponent_sum cross
  have branches : k%4 = 1 ∨ k%4 = 3 := by omega
  rcases branches with hk | hk
  · have h := signed_gap_image (n := 4) sevenOrderFour hk
      (by decide +kernel) (by decide +kernel) (by decide +kernel) cross
    have test := test_preserved 2 h (by decide +kernel)
    have cut := seven_table (residue 4 a) (residue 4 b) (residue 4 c)
    simp only [residue_val,Nat.cast_ofNat] at cut
    have pass := cut (by omega) (by omega) (by omega) test
    left
    exact ⟨hk,pass.1,pass.2,by omega⟩
  · have h := signed_gap_image (n := 8) tenOrderFour hk
      (by decide +kernel) (by decide +kernel) (by decide +kernel) cross
    have test := test_preserved 2 h (by decide +kernel)
    have cut := ten_table (residue 8 a) (residue 8 b) (residue 8 c)
    simp only [residue_val,Nat.cast_ofNat] at cut
    have pass := cut (by omega) (by omega) (by omega) test ((moved_points h).trans fixed_point_test.1)
    right
    rcases pass with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
    · exact Or.inr ⟨by omega,ha,hb,hc,by omega⟩
    · exact Or.inl ⟨by omega,ha,hb,hc,by omega⟩

theorem odd_sign {k a b c : ℤ} (odd : k%2 = 1) (pinch : 4 ∣ b ∨ 3 ∣ c)
    (cross : Modulo (b5*r3^k) r3 (gapWord a b c)) :
    k+a+b+c = (if k%8 = 7 then -1 else 1) := by
  have h := odd_profile odd pinch cross
  unfold OddProfile at h
  split <;> omega

private def nineOrderSix := model
  (([1,2] : List (Fin 9)).formPerm * ([3,4,5,6,7,8] : List (Fin 9)).formPerm)
  ([0,3,8,1,2,5,4,6,7] : List (Fin 9)).formPerm

theorem power_obstruction {G : Type*} [Group G] (h : F →* G) {u v : F} (n : ℕ)
    (kill : h u = 1) (hf : h r3^n = 1) (hv : h v^n ≠ 1) : ¬ Modulo u r3 v := by
  intro cross
  obtain ⟨g,plus | minus⟩ := relator_image h kill cross
  · exact hv (by rw [plus,conj_pow,hf]; simp)
  · exact hv (by rw [minus,conj_pow,inv_pow,hf]; simp)

private theorem last_three {k a b c : ℤ} (len : 3+|a|+|b|+|c| = 11)
    (old : a%2 = 0 ∧ b%6 = a%6+1 ∧ c%6 = 3) (profile : OddProfile k a b c) :
    (k = 7 ∧ a = 0 ∧ b = -5 ∧ c = -3) ∨ (k = 9 ∧ a = 0 ∧ b = -5 ∧ c = -3) ∨
    (k = 1 ∧ a = 4 ∧ b = -1 ∧ c = -3) := by
  have cs : c = -3 ∨ c = 3 := by
    have := abs_nonneg a
    have := abs_nonneg b
    have := le_abs_self c
    have := neg_le_abs c
    omega
  have sum : |a|+|b| = 5 := by
    rcases cs with rfl | rfl <;> norm_num at len <;> omega
  have pairs : (a = 0 ∧ b = -5) ∨ (a = 2 ∧ b = -3) ∨
      (a = 2 ∧ b = 3) ∨ (a = 4 ∧ b = -1) := by
    simp only [abs_eq_max_neg] at sum
    omega
  rcases pairs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases cs with rfl | rfl <;> norm_num [OddProfile] at profile <;> omega

/-- 長さ11では、最後に残る三組のいずれも U を消すと f と V の位数が異なる。 -/
theorem length_eleven_excluded {k a b c : ℤ} (pinch : 4 ∣ b ∨ 3 ∣ c)
    (len : 3+|a|+|b|+|c| = 11) : ¬ Modulo (b5*r3^k) r3 (gapWord a b c) := by
  intro cross
  have odd : k%2 = 1 := by
    by_contra! even
    have cases : k%4 = 0 ∨ k%4 = 2 := by omega
    rcases cases with hk | hk
    · have := ThreeGapEven.length_zero hk pinch cross; omega
    · have := ThreeGapEven.length_two hk cross; omega
  have last := last_three len (forward_odd_residues pinch cross odd) (odd_profile odd pinch cross)
  rcases last with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact power_obstruction nineOrderSix 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) cross
  · exact power_obstruction nineOrderThree 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) cross
  · exact power_obstruction eightOrderThree 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) cross

theorem min_length {k a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0)
    (h : Conditions (b5*r3^k) (gapWord a b c)) : 12 ≤ 3+|a|+|b|+|c| := by
  have old := ThreeGapEven.min_length hb hc h
  obtain ⟨pinch,cross,_⟩ := (conditions_iff k a b c).mp h
  by_contra! short
  exact length_eleven_excluded pinch (by omega) cross

/-- 奇数枝では a が偶数、b,c が奇数なので、最初に残る語長は少なくとも13。 -/
theorem odd_min_length {k a b c : ℤ} (odd : k%2 = 1) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : Conditions (b5*r3^k) (gapWord a b c)) : 13 ≤ 3+|a|+|b|+|c| := by
  have bound := min_length hb hc h
  have parities := odd_residues h odd
  simp only [abs_eq_max_neg] at bound ⊢
  omega

private def modSixCandidates :=
  (ThreeGapEven.gapCandidates 8).filter fun (_,a,b,c) =>
    decide (a%2 = 0 ∧ b%6 = a%6+1 ∧ c%6 = 3)

theorem length_eleven_counts : (ThreeGapEven.gapCandidates 8).length = 136 ∧
    modSixCandidates.length = 16 ∧
    modSixCandidates.countP (fun (k,a,b,c) => decide (OddProfile k a b c)) = 3 := by
  decide +kernel

end AK3.E3ReturnQuestion.ThreeGapOdd
