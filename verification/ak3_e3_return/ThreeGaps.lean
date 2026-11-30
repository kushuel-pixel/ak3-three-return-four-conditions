import PowerFamilies

/-! 第一語 V に x または X がちょうど3回現れる場合の E₃ 側の条件。
巡回移動・反転で符号の並びを x,x,X にした後の三つの指数を a,b,c とする。 -/
namespace AK3.E3ReturnQuestion.ThreeGaps

open Verify AtomicSemantics Candidate.AK3AtomicInvariants Candidate.AK3TwoMix
open Candidate.AK3Nonconjugacy MiddleQuotients PrimitiveSlice

def gapWord (a b c : ℤ) : F := x*y^a*x*y^b*x⁻¹*y^c

private def syllables (a b c : ℤ) : List (ℤˣ × Base) :=
  [(-1, Multiplicative.ofAdd a), (-1, Multiplicative.ofAdd b), (1, Multiplicative.ofAdd c)]

private def repeated (a b c : ℤ) : ℕ → List (ℤˣ × Base)
  | 0 => []
  | n+1 => syllables a b c ++ repeated a b c n

private theorem repeated_chain (a b c : ℤ) (hb : ¬ 4 ∣ b) (hc : ¬ 3 ∣ c) (n : ℕ) :
    (repeated a b c n).IsChain Adjacent := by
  have notB : Multiplicative.ofAdd b ∉ B := by
    rintro ⟨z,h⟩
    exact hb ⟨z.toAdd, (congrArg Multiplicative.toAdd h).symm⟩
  have notA : Multiplicative.ofAdd c ∉ A := by
    rintro ⟨z,h⟩
    exact hc ⟨z.toAdd, (congrArg Multiplicative.toAdd h).symm⟩
  have chain : (syllables a b c).IsChain Adjacent := by
    refine List.isChain_cons_cons.mpr ⟨fun _ => rfl,
      List.isChain_cons_cons.mpr ⟨fun h => (notB h).elim,List.IsChain.singleton _⟩⟩
  induction n with
  | zero => exact List.isChain_nil
  | succ n ih =>
    refine List.isChain_append.mpr ⟨chain,ih,?_⟩
    intro w hw v hv
    have e : w = (1, Multiplicative.ofAdd c) := by simpa [syllables,eq_comm] using hw
    subst w
    exact fun h => (notA h).elim

private theorem long_powers (a b c : ℤ) (hb : ¬ 4 ∣ b) (hc : ¬ 3 ∣ c) (n : ℕ) :
    L (image (gapWord a b c)^n) = 3*n := by
  let letter := fun v : ℤˣ × Base => (HNNExtension.t : H) ^ (v.1 : ℤ) * HNNExtension.of v.2
  have block_eq : ((syllables a b c).map letter).prod = image (gapWord a b c) := by
    simp only [gapWord,map_mul,map_zpow,map_inv,image_x,image_y,base_one_zpow]
    simp [syllables,letter,t,base,mul_assoc]
  have prod_eq : ((repeated a b c n).map letter).prod = image (gapWord a b c)^n := by
    induction n with
    | zero => simp [repeated]
    | succ n ih => rw [repeated,List.map_append,List.prod_append,block_eq,ih,pow_succ']
  have len : ∀ j, (repeated a b c j).length = 3*j := by
    intro j
    induction j with
    | zero => rfl
    | succ n ih => simp [repeated,syllables,ih]; omega
  let w : HNNExtension.NormalWord.ReducedWord Base A B :=
    ⟨1,repeated a b c n,repeated_chain a b c hb hc n⟩
  have e : w.prod phi = image (gapWord a b c)^n := by
    simpa [w,HNNExtension.NormalWord.ReducedWord.prod,letter] using prod_eq
  rw [← e]
  exact (hnnLength_reduced phi transversal w).trans (len n)

private theorem no_pinch (a b c : ℤ) (hb : ¬ 4 ∣ b) (hc : ¬ 3 ∣ c) :
    ¬ Modulo r3 (x*y) (gapWord a b c) := by
  intro cond
  have hs := relator_image image image_r3 cond
  have end_eq : x*y = ak (-1) := by decide +kernel
  rw [end_eq] at hs
  exact not_signedConj_of_power_growth L (image (ak (-1))) (image (gapWord a b c))
    L_one (hnnLength_left_bound phi transversal) (ak_left_bounds (-1)) (long_powers a b c hb hc)
    (signed_symm hs)

private abbrev q := quotientMap r3

/-- f=1 の関係式を任意の整数乗に適用する。 -/
theorem transport (z : ℤ) : (q x)⁻¹ * (q y)^(3*z) * q x = (q y)^(4*z) := by
  have h : (q x)⁻¹ * (q y)^3 * q x = (q y)^4 := by
    have rel := quotientMap_relator r3
    change q (X*y^3*x*Y^4) = 1 at rel
    simp only [X,Y,map_mul,map_inv,map_pow,inv_pow,mul_inv_eq_one] at rel
    exact rel
  have h' : (q x)⁻¹ * (q y)^(3:ℤ) * ((q x)⁻¹)⁻¹ = (q y)^(4:ℤ) := by simpa using h
  have hz := congrArg (fun g => g^z) h'
  rw [conj_zpow (a := (q x)⁻¹)] at hz
  simpa only [inv_inv,← zpow_mul] using hz

/-- y の共役で xy の y 指数を移動する。 -/
theorem shift (z : ℤ) :
    (q y)^(3*z) * (q x * q y) * ((q y)^(3*z))⁻¹ = q x * (q y)^(z+1) := by
  have h := transport z
  calc
    _ = q x * ((q x)⁻¹ * (q y)^(3*z) * q x) * q y * ((q y)^(3*z))⁻¹ := by group
    _ = _ := by rw [h]; group

private theorem all_single (m : ℤ) : SignedConj (q (x*y)) (q x * (q y)^m) := by
  exact ⟨(q y)^(3*(m-1)),Or.inl (by simpa [map_mul] using (shift (m-1)).symm)⟩

private theorem pinch_b (a z c : ℤ) : Modulo r3 (x*y) (gapWord a (4*z) c) := by
  have h : q x * (q y)^(4*z) * (q x)⁻¹ = (q y)^(3*z) := by rw [← transport z]; group
  have e : q (gapWord a (4*z) c) = q x * (q y)^(a+3*z+c) := by
    simp only [gapWord,map_mul,map_zpow,map_inv]
    calc
      _ = q x * (q y)^a * (q x * (q y)^(4*z) * (q x)⁻¹) * (q y)^c := by group
      _ = _ := by rw [h]; group
  unfold Modulo
  rw [e]
  exact all_single _

private theorem pinch_c (a b z : ℤ) : Modulo r3 (x*y) (gapWord a b (3*z)) := by
  let g := q x * (q y)^a
  have e : q (gapWord a b (3*z)) =
      g * (q x * (q y)^(b+4*z+a)) * g⁻¹ := by
    simp only [gapWord,map_mul,map_zpow,map_inv,g]
    calc
      _ = (q x * (q y)^a) * (q x * (q y)^b * ((q x)⁻¹ * (q y)^(3*z) * q x) * (q y)^a) *
          (q x * (q y)^a)⁻¹ := by group
      _ = _ := by rw [transport]; group
  unfold Modulo
  rw [e]
  exact signed_conj (all_single _) g

/-- E₃ 側の共役条件を満たす指数の必要十分条件。 -/
theorem endpoint_iff (a b c : ℤ) : Modulo r3 (x*y) (gapWord a b c) ↔ 4 ∣ b ∨ 3 ∣ c := by
  constructor
  · intro h
    by_contra! H
    exact no_pinch a b c H.1 H.2 h
  · rintro (⟨z,rfl⟩ | ⟨z,rfl⟩)
    · exact pinch_b a z c
    · exact pinch_c a b z

/-- 両端の条件を消去すると、指数の整除条件と二つの交差する共役条件が残る。 -/
theorem conditions_iff (k a b c : ℤ) :
    Conditions (b5*r3^k) (gapWord a b c) ↔
    (4 ∣ b ∨ 3 ∣ c) ∧ Modulo (b5*r3^k) r3 (gapWord a b c) ∧
      Modulo (gapWord a b c) r3 (b5*r3^k) := by
  have hf : FreeGroup.mk f = r3 := by decide +kernel
  have hs : FreeGroup.mk S.2 = b5 := by decide +kernel
  have side := outer_short
  rw [hf] at side
  unfold Conditions
  rw [hf,hs]
  constructor
  · rintro ⟨_,right,uv,vu⟩
    exact ⟨(endpoint_iff a b c).mp (signed_trans (signed_symm side) right),uv,vu⟩
  · rintro ⟨pinch,uv,vu⟩
    refine ⟨?_,signed_trans side ((endpoint_iff a b c).mpr pinch),uv,vu⟩
    simpa [Modulo,map_mul,map_zpow,quotientMap_relator] using signed_refl (q b5)

private def exponent (k : ℤ) : F →* Multiplicative ℤ :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (if i = 0 then k else 1)

theorem forward_exponent_sum {k a b c : ℤ} (h : Modulo (b5*r3^k) r3 (gapWord a b c)) :
    k+a+b+c = 1 ∨ k+a+b+c = -1 := by
  let e := exponent k
  have ex : (e x).toAdd = k := by simp [e,exponent,x]
  have ey : (e y).toAdd = 1 := rfl
  have ef : (e r3).toAdd = -1 := by
    simp only [r3,X,Y,map_mul,map_inv,map_pow,toAdd_mul,toAdd_inv,toAdd_pow,
      nsmul_eq_mul,ex,ey]
    ring
  have es : (e b5).toAdd = k := by
    simp only [b5,X,Y,map_mul,map_inv,map_pow,toAdd_mul,toAdd_inv,toAdd_pow,
      nsmul_eq_mul,ex,ey]
    ring
  have ev : (e (gapWord a b c)).toAdd = k+a+b+c := by
    simp only [gapWord,map_mul,map_zpow,map_inv,toAdd_mul,toAdd_zpow,toAdd_inv,
      zsmul_eq_mul,Int.cast_id,ex,ey]
    ring
  have kill : e (b5*r3^k) = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [map_mul,map_zpow,toAdd_mul,toAdd_zpow,es,ef,toAdd_one,zsmul_eq_mul,
      Int.cast_id,mul_neg_one,add_neg_cancel]
  obtain ⟨z,plus | minus⟩ := relator_image e kill h
  · right
    have eq := congrArg Multiplicative.toAdd plus
    simp only [toAdd_mul,toAdd_inv,ev,ef] at eq
    omega
  · left
    have eq := congrArg Multiplicative.toAdd minus
    simp only [toAdd_mul,toAdd_inv,ev,ef] at eq
    omega

theorem exponent_sum {k a b c : ℤ} (h : Conditions (b5*r3^k) (gapWord a b c)) :
    k+a+b+c = 1 ∨ k+a+b+c = -1 :=
  forward_exponent_sum ((conditions_iff k a b c).mp h).2.1

open PowerFamilies (model periodic powerTest test_preserved)
private def nine := model (n := 9) ([1,2,3,4,5,6,7,8] : List (Fin 9)).formPerm
  (([0,1,6,3,2,8] : List (Fin 9)).formPerm * ([4,5,7] : List (Fin 9)).formPerm)

private def modSix (z : ℤ) : Fin 6 := ⟨(z%6).toNat, by omega⟩
private theorem modSix_val (z : ℤ) : ((modSix z).val : ℤ) = z%6 :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

private theorem nine_table : ∀ i j l : Fin 6,
    powerTest 1 (nine x * nine y ^ i.val * nine x * nine y ^ j.val *
      (nine x)⁻¹ * nine y ^ l.val) →
    i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ l.val % 2 = 1 := by decide +kernel

theorem forward_odd_residues {k a b c : ℤ} (pinch : 4 ∣ b ∨ 3 ∣ c)
    (cross : Modulo (b5*r3^k) r3 (gapWord a b c))
    (odd : k%2 = 1) : a%2 = 0 ∧ b%6 = a%6+1 ∧ c%6 = 3 := by
  have kill : nine (b5*r3^k) = 1 := by
    rw [map_mul,map_zpow,periodic (n := 2) (by decide +kernel : nine r3^2 = 1) k]
    change nine b5 * nine r3^(k%2) = 1
    rw [odd]
    decide +kernel
  have s := test_preserved 1 (relator_image nine kill cross)
    (by decide +kernel : powerTest 1 (nine r3))
  have exp (z : ℤ) : nine y^z = nine y^(modSix z).val := by
    rw [periodic (n := 6) (by decide +kernel : nine y^6 = 1) z]
    change nine y ^ (z%6) = _
    rw [← modSix_val,zpow_natCast]
  simp only [gapWord,map_mul,map_inv,map_zpow,exp] at s
  obtain ⟨hh,hb,hc⟩ := nine_table _ _ _ s
  have va := modSix_val a
  have vb := modSix_val b
  have vc := modSix_val c
  rcases pinch with h | h <;> omega

/-- 奇数 k で接続するために残るのは、6を法として三組の指数だけ。 -/
theorem odd_residues {k a b c : ℤ} (h : Conditions (b5*r3^k) (gapWord a b c))
    (odd : k%2 = 1) : a%2 = 0 ∧ b%6 = a%6+1 ∧ c%6 = 3 := by
  obtain ⟨pinch,cross,_⟩ := (conditions_iff k a b c).mp h
  exact forward_odd_residues pinch cross odd

end AK3.E3ReturnQuestion.ThreeGaps
