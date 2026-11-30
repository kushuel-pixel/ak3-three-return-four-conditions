import ThreeGapShort
import Mathlib.Tactic.Eval

/-! U = s f^k を消す三つの有限表現から、偶数 k での V の指数と長さを制限する。
第一行への右乗算が三回の枝に適用する。 -/
namespace AK3.E3ReturnQuestion.ThreeGapEven

open Verify AtomicSemantics Candidate.AK3AtomicInvariants
open MiddleQuotients ThreeGaps PrimitiveSlice PowerFamilies

set_option maxRecDepth 16000

private def fortyTwo := model
  (projectivePerm 41 0 40 1 1 (by decide +kernel) (by decide +kernel))
  (projectivePerm 41 0 13 22 18 (by decide +kernel) (by decide +kernel))

def gapImage {d : ℕ} (h : F →* Equiv.Perm (Fin d)) (a b c : ℕ) :=
  h x * h y^a * h x * h y^b * (h x)⁻¹ * h y^c

def residue (n : ℕ) [NeZero n] (z : ℤ) : Fin n :=
  ⟨(z % n).toNat, by
    have pos := NeZero.pos n
    have lo := Int.emod_nonneg z (show (n : ℤ) ≠ 0 by omega)
    have hi := Int.emod_lt_of_pos z (show 0 < (n : ℤ) by omega)
    omega⟩

theorem residue_val (n : ℕ) [NeZero n] (z : ℤ) :
    ((residue n z).val : ℤ) = z % n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne n))

theorem signed_gap_image {d n : ℕ} [NeZero n] (h : F →* Equiv.Perm (Fin d))
    {k a b c r : ℤ} (hr : k%4 = r) (hk : h b5 * (h r3)^r = 1)
    (hf : h r3^4 = 1) (hy : h y^n = 1)
    (cross : Modulo (b5*r3^k) r3 (gapWord a b c)) :
    SignedConj (h r3) (gapImage h (residue n a) (residue n b) (residue n c)) := by
  have per (z : ℤ) : h r3^z = h r3^(z%4) := periodic hf z
  have kill : h (b5*r3^k) = 1 := by rw [map_mul,map_zpow,per k,hr,hk]
  have reduce (z : ℤ) : h y^z = h y^(residue n z).val := by
    rw [periodic hy z,← residue_val n z,zpow_natCast]
  simpa only [gapImage,gapWord,map_mul,map_inv,map_zpow,reduce] using
    relator_image h kill cross

/-- 一方向の条件だけを使う。f の位数が4で U が消えれば V の位数も4。 -/
private theorem required_test {d n : ℕ} [NeZero n] (h : F →* Equiv.Perm (Fin d))
    {k a b c r : ℤ} (hr : k%4 = r) (hk : h b5 * (h r3)^r = 1)
    (hf : powerTest 2 (h r3)) (hy : h y^n = 1)
    (cross : Modulo (b5*r3^k) r3 (gapWord a b c)) :
    powerTest 2 (gapImage h (residue n a) (residue n b) (residue n c)) :=
  test_preserved 2 (signed_gap_image h hr hk hf.1 hy cross) hf

/- 各置換は44点以下で作用する。x, x⁻¹, y⁰, …, yⁿ⁻¹ の各点での値を
6ビットずつ格納し、元の置換と全点で一致することをカーネルで検算する。 -/
private def encode {d} (h : F →* Equiv.Perm (Fin d)) (n : ℕ) : ℕ :=
  let perms := h x :: (h x)⁻¹ :: (List.range n).map (fun j => h y ^ j)
  (perms.flatMap (fun p => List.ofFn (fun i => (p i).val))).foldr (fun v acc => v + acc*64) 0

private def entry (d table row pt : ℕ) := (table >>> (6*(row*d+pt))) % 64

private abbrev TableOK {d} (h : F →* Equiv.Perm (Fin d)) (n table : ℕ) :=
  (∀ p : Fin d, entry d table 0 p.val = ((h x) p).val) ∧
  (∀ p : Fin d, entry d table 1 p.val = (((h x)⁻¹) p).val) ∧
  (∀ i : Fin n, ∀ p : Fin d, entry d table (i.val+2) p.val = ((h y ^ i.val) p).val)

private def atPoint (d table a b c pt : ℕ) :=
  let act := entry d table
  act 0 (act (a+2) (act 0 (act (b+2) (act 1 (act (c+2) pt)))))

private abbrev tabCheck (d table a b c : ℕ) :=
  let step := atPoint d table a b c
  let twice := fun i => step (step i)
  (∀ p : Fin d, twice (twice p.val) = p.val) ∧ ¬ ∀ p : Fin d, twice p.val = p.val

private theorem tabCheck_iff {d n table} {h : F →* Equiv.Perm (Fin d)} (ok : TableOK h n table)
    (i j l : Fin n) : tabCheck d table i j l ↔ powerTest 2 (gapImage h i j l) := by
  let w := gapImage h i j l
  let step := atPoint d table i j l
  have spec (p : Fin d) : step p.val = (w p).val := by
    simp only [step,atPoint,w,gapImage,Equiv.Perm.mul_apply,ok.2.2,ok.2.1,ok.1]
  have twice (p : Fin d) : step (step p.val) = ((w^2) p).val := by
    rw [spec,spec,pow_two,Equiv.Perm.mul_apply]
  have four (p : Fin d) : step (step (step (step p.val))) = ((w^4) p).val := by
    rw [twice,twice,show w^4 = w^2*w^2 by group,Equiv.Perm.mul_apply]
  have one (g : Equiv.Perm (Fin d)) : (∀ p, (g p).val = p.val) ↔ g = 1 :=
    ⟨fun eq => Equiv.ext (fun p => Fin.ext (eq p)),fun eq p => by rw [eq]; rfl⟩
  change ((∀ p : Fin d, step (step (step (step p.val))) = p.val) ∧
    ¬ ∀ p : Fin d, step (step p.val) = p.val) ↔ w^4 = 1 ∧ ¬ w^2 = 1
  simp_rw [four]
  simp only [twice,one]

private def tab12 : ℕ := eval% encode twelve 10
private def tab42 : ℕ := eval% encode fortyTwo 10
private def tab44 : ℕ := eval% encode fortyFour 14
private theorem checked12 : TableOK twelve 10 tab12 := by decide +kernel
private theorem checked42 : TableOK fortyTwo 10 tab42 := by decide +kernel
private theorem checked44 : TableOK fortyFour 14 tab44 := by decide +kernel

/-- k=0 (mod 4) の二表現をともに通る、順序つきの指数の剰余。 -/
def zeroResidues : List (ℤ × ℤ × ℤ) :=
  [(0,1,8),(0,2,9),(0,8,1),(0,9,2),(3,1,5),(3,5,1),
   (4,2,5),(4,5,2),(6,5,8),(6,8,5),(7,5,9),(7,9,5)]

private theorem zero_table : ∀ i j l : Fin 10,
    (powerTest 2 (gapImage twelve i j l) ∧ powerTest 2 (gapImage fortyTwo i j l)) ↔
      ((i.val : ℤ),(j.val : ℤ),(l.val : ℤ)) ∈ zeroResidues := by
  simp_rw [← tabCheck_iff checked12,← tabCheck_iff checked42]
  intro i
  fin_cases i <;> decide +kernel

theorem residues_zero {k a b c : ℤ} (hk : k%4 = 0)
    (cross : Modulo (b5*r3^k) r3 (gapWord a b c)) :
    (a%10,b%10,c%10) ∈ zeroResidues := by
  have h₁ := required_test (n := 10) twelve hk (by decide +kernel) (by decide +kernel)
    (by decide +kernel) cross
  have h₂ := required_test (n := 10) fortyTwo hk (by decide +kernel) (by decide +kernel)
    (by decide +kernel) cross
  simpa only [residue_val,Nat.cast_ofNat] using (zero_table _ _ _).mp ⟨h₁,h₂⟩

private def distance (i : Fin 14) : ℤ := min (i.val : ℤ) (14 - i.val)

private theorem distance_le (z : ℤ) : distance (residue 14 z) ≤ |z| := by
  simp only [distance,residue_val]
  have := le_abs_self z
  have := neg_le_abs z
  omega

private theorem two_table : ∀ i j l : Fin 14, powerTest 2 (gapImage fortyFour i j l) →
    13 ≤ distance i + distance j + distance l := by
  simp_rw [← tabCheck_iff checked44]
  intro i
  fin_cases i <;> decide +kernel

/-- この枝では整除条件を使う前から、三つの指数の絶対値の和が13以上。 -/
theorem length_two {k a b c : ℤ} (hk : k%4 = 2)
    (cross : Modulo (b5*r3^k) r3 (gapWord a b c)) : 16 ≤ 3+|a|+|b|+|c| := by
  have test := required_test (n := 14) fortyFour hk (by decide +kernel) (by decide +kernel)
    (by decide +kernel) cross
  have bound := two_table _ _ _ test
  have := distance_le a
  have := distance_le b
  have := distance_le c
  omega

theorem length_zero {k a b c : ℤ} (hk : k%4 = 0) (pinch : 4 ∣ b ∨ 3 ∣ c)
    (cross : Modulo (b5*r3^k) r3 (gapWord a b c)) : 12 ≤ 3+|a|+|b|+|c| := by
  have residues := residues_zero hk cross
  simp only [zeroResidues,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at residues
  have := le_abs_self a
  have := le_abs_self b
  have := le_abs_self c
  have := neg_le_abs a
  have := neg_le_abs b
  have := neg_le_abs c
  omega

/-- 長さ10の候補は全て、U を消す側の共役条件で排除される。 -/
theorem length_ten_excluded {k a b c : ℤ} (pinch : 4 ∣ b ∨ 3 ∣ c)
    (len : 3+|a|+|b|+|c| = 10) : ¬ Modulo (b5*r3^k) r3 (gapWord a b c) := by
  intro cross
  have sign := forward_exponent_sum cross
  have parity (z : ℤ) : |z| % 2 = z % 2 := by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; omega
  have pa := parity a
  have pb := parity b
  have pc := parity c
  have even : k%4 = 0 ∨ k%4 = 2 := by omega
  rcases even with h | h
  · have := length_zero h pinch cross; omega
  · have := length_two h cross; omega

/-- x,x,X が残る中央語では、以前の長さ9以下の排除と合わせると長さ11以上。 -/
theorem min_length {k a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0)
    (h : Conditions (b5*r3^k) (gapWord a b c)) : 11 ≤ 3+|a|+|b|+|c| := by
  have old := ThreeGapShort.min_length hb hc h
  obtain ⟨pinch,cross,_⟩ := (conditions_iff k a b c).mp h
  by_contra! short
  exact length_ten_excluded pinch (by omega) cross

/-- 三つの間隔の絶対値の和を固定し、入口条件と指数和を満たす (k,a,b,c) を列挙する。 -/
def gapCandidates (total : ℕ) : List (ℤ × ℤ × ℤ × ℤ) := do
  let exps := (List.range (2*total+1)).map (fun i => (i : ℤ) - total)
  let a ← exps
  let b ← exps
  let c ← exps
  guard (b ≠ 0 ∧ c ≠ 0 ∧ (4 ∣ b ∨ 3 ∣ c) ∧ |a|+|b|+|c| = total)
  let sign ← [1,-1]
  pure (sign-a-b-c,a,b,c)

def lengthTenCandidates := gapCandidates 7

theorem length_ten_counts : lengthTenCandidates.length = 96 ∧
    lengthTenCandidates.countP (fun t => t.1 % 4 == 0) = 48 ∧
    lengthTenCandidates.countP (fun t => t.1 % 4 == 2) = 48 := by decide +kernel

end AK3.E3ReturnQuestion.ThreeGapEven
