import PrimitiveSlice

/-! U = s f^k, V = xy^m の全整数対を、三つの置換表現で除外する。 -/
namespace AK3.E3ReturnQuestion.PowerFamilies

open Verify AtomicSemantics Candidate.AK3AtomicInvariants Candidate.AK3TwoMix
open MiddleQuotients TwoSidedD PrimitiveSlice

def model {n : ℕ} (a b : Equiv.Perm (Fin n)) : F →* Equiv.Perm (Fin n) :=
  FreeGroup.lift fun i => if i = 0 then a else b

private def four := model (n := 4) ([0,1,2,3] : List (Fin 4)).formPerm (Equiv.swap 2 3)

/-- 有限射影直線。p は無限遠点、0,…,p−1 はアフィン座標。 -/
private def projectivePoint (p : ℕ) [NeZero p] (a b c d : ZMod p) (i : Fin (p+1)) :
    Fin (p+1) :=
  let t : ZMod p := i.val
  let num := if i.val = p then a else a*t+b
  let den := if i.val = p then c else c*t+d
  if den = 0 then Fin.last p else ⟨(num*den⁻¹).val, Nat.lt_succ_of_lt (ZMod.val_lt _)⟩

def projectivePerm (p : ℕ) [NeZero p] (a b c d : ZMod p)
    (hl : Function.LeftInverse (projectivePoint p d (-b) (-c) a) (projectivePoint p a b c d))
    (hr : Function.RightInverse (projectivePoint p d (-b) (-c) a) (projectivePoint p a b c d)) :
    Equiv.Perm (Fin (p+1)) :=
  ⟨projectivePoint p a b c d, projectivePoint p d (-b) (-c) a, hl, hr⟩

set_option maxRecDepth 8000
def twelve := model
  (projectivePerm 11 0 10 1 1 (by decide +kernel) (by decide +kernel))
  (projectivePerm 11 1 9 2 9 (by decide +kernel) (by decide +kernel))
def fortyFour := model
  (projectivePerm 43 0 42 1 0 (by decide +kernel) (by decide +kernel))
  (projectivePerm 43 1 0 12 2 (by decide +kernel) (by decide +kernel))

/-- p=1 は位数2、p=2 は位数4のテスト。 -/
abbrev powerTest {H : Type*} [Group H] (p : ℕ) (g : H) : Prop :=
  g ^ (2*p) = 1 ∧ g^p ≠ 1

theorem test_preserved {H : Type*} [Group H] {u v : H} (p : ℕ)
    (signed : SignedConj u v) (hu : powerTest p u) : powerTest p v := by
  obtain ⟨c,h | h⟩ := signed
  · simpa [h,powerTest,conj_pow,mul_inv_eq_one] using hu
  · simpa [h,powerTest,conj_pow,inv_pow,mul_inv_eq_one] using hu

theorem periodic {H : Type*} [Group H] {g : H} {n : ℕ} (hg : g^n = 1) (k : ℤ) :
    g^k = g^(k % (n : ℤ)) := by
  calc
    g^k = g^(k % n + n * (k/n)) := congrArg (fun i : ℤ => g^i) (Int.emod_add_mul_ediv k n).symm
    _ = _ := by rw [zpow_add,zpow_mul,zpow_natCast,hg,one_zpow,mul_one]

private theorem exclude_residue {H : Type*} [Group H] (h : F →* H) {k m : ℤ}
    {nf ny r p : ℕ} (hy : 0 < ny) (hk : k % (nf : ℤ) = r)
    (hf : h r3 ^ nf = 1) (hs : h b5 * h r3 ^ r = 1) (yp : h y ^ ny = 1)
    (tf : powerTest p (h r3)) (tv : ∀ j : Fin ny, ¬ powerTest p (h x * h y ^ j.val)) :
    ¬ Modulo (b5 * r3^k) r3 (x*y^m) := by
  intro hab
  have kill : h (b5 * r3^k) = 1 := by
    rw [map_mul,map_zpow,periodic hf k,hk,zpow_natCast,hs]
  have test := test_preserved p (relator_image h kill hab) tf
  rw [map_mul,map_zpow,periodic yp m] at test
  have bound := Int.emod_lt_of_pos m (show 0 < (ny : ℤ) by exact_mod_cast hy)
  let j : Fin ny := ⟨(m % ny).toNat, by omega⟩
  have hj : (j.val : ℤ) = m % ny := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  exact tv j (by rwa [← hj,zpow_natCast] at test)

private theorem odd_case {k m : ℤ} (hk : k % 2 = 1) :
    ¬ Modulo (b5 * r3^k) r3 (x*y^m) := by
  apply exclude_residue four (nf := 2) (ny := 2) (r := 1) (p := 1) (by decide) hk <;>
    decide +kernel

private theorem zero_case {k m : ℤ} (hk : k % 4 = 0) :
    ¬ Modulo (b5 * r3^k) r3 (x*y^m) := by
  apply exclude_residue twelve (nf := 4) (ny := 10) (r := 0) (p := 2) (by decide) hk <;>
    decide +kernel

private theorem two_case {k m : ℤ} (hk : k % 4 = 2) :
    ¬ Modulo (b5 * r3^k) r3 (x*y^m) := by
  apply exclude_residue fortyFour (nf := 4) (ny := 14) (r := 2) (p := 2) (by decide) hk <;>
    decide +kernel

/-- U を消す商で、f は xy^m と反転を許しても共役にならない。 -/
theorem nonconjugacy (k m : ℤ) : ¬ Modulo (b5 * r3^k) r3 (x*y^m) := by
  have cases : k % 2 = 1 ∨ k % 4 = 0 ∨ k % 4 = 2 := by omega
  rcases cases with h | h | h
  · exact odd_case h
  · exact zero_case h
  · exact two_case h

/-- 両語の共役と反転を別々に許しても、四つの中央条件は満たせない。 -/
theorem family_excluded {u v : F} (k m : ℤ)
    (hu : SignedConj (b5 * r3^k) u) (hv : SignedConj (x*y^m) v) : ¬ Conditions u v := by
  intro h
  let q := quotientMap (b5 * r3^k)
  have killed : q u = 1 := by
    have su := Candidate.AK3Nonconjugacy.signedConj_map q hu
    rw [show q (b5*r3^k) = 1 from quotientMap_relator _] at su
    exact (one_signed_iff _).mp su
  have cross := h.2.2.1
  rw [show FreeGroup.mk f = r3 from by decide +kernel] at cross
  exact nonconjugacy k m (signed_trans (relator_image q killed cross)
    (signed_symm (Candidate.AK3Nonconjugacy.signedConj_map q hv)))

theorem no_middle_step (k m : ℤ) (d : Word) :
    ¬ Fits (b5 * r3^k).toWord d (x*y^m).toWord := by
  intro fit
  have h := (exists_fit_iff _ _ FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord).mp ⟨d,fit⟩
  exact family_excluded k m (signed_refl _) (signed_refl _) (by simpa only [FreeGroup.mk_toWord] using h)

open Verify.ReducedWords (xLetter XLetter)

def xLetters (w : Word) : ℕ := w.count xLetter + w.count XLetter

private theorem mk_cons (a : Letter) (w : Word) :
    FreeGroup.mk (a::w) = FreeGroup.mk [a] * FreeGroup.mk w := (FreeGroup.mul_mk (L₁ := [a]) (L₂ := w)).symm

private theorem only_y {w : Word} (h : xLetters w = 0) : ∃ n : ℤ, FreeGroup.mk w = y^n := by
  induction w with
  | nil => exact ⟨0,by rw [zpow_zero]; rfl⟩
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    have zero : xLetters w = 0 := by
      simp only [xLetters,List.count_cons] at h ⊢
      omega
    obtain ⟨n,hn⟩ := ih zero
    rw [mk_cons,hn]
    fin_cases i <;> cases b
    · simp [xLetters,xLetter,XLetter] at h
    · simp [xLetters,xLetter,XLetter] at h
    · exact ⟨-1+n,by rw [zpow_add,zpow_neg_one]; rfl⟩
    · exact ⟨1+n,by rw [zpow_add,zpow_one]; rfl⟩

private theorem one_x_form {w : Word} (h : xLetters w = 1) :
    ∃ m : ℤ, SignedConj (x*y^m) (FreeGroup.mk w) := by
  have split : ∃ l : Letter, (l = xLetter ∨ l = XLetter) ∧ l ∈ w := by
    dsimp [xLetters] at h
    by_cases pos : 0 < w.count xLetter
    · exact ⟨_,Or.inl rfl,List.count_pos_iff.mp pos⟩
    · exact ⟨_,Or.inr rfl,List.count_pos_iff.mp (by omega : 0 < w.count XLetter)⟩
  obtain ⟨l,kind,mem⟩ := split
  obtain ⟨p,t,rfl⟩ := List.append_of_mem mem
  have zero : xLetters p = 0 ∧ xLetters t = 0 := by
    rcases kind with rfl | rfl <;>
      simp [xLetters,xLetter,XLetter] at h ⊢ <;> omega
  obtain ⟨a,ha⟩ := only_y zero.1
  obtain ⟨b,hb⟩ := only_y zero.2
  rw [← FreeGroup.mul_mk,mk_cons,ha,hb]
  rcases kind with rfl | rfl
  · refine ⟨a+b,y^a,Or.inl ?_⟩
    change y^a * (x * y^b) = y^a * (x * y^(a+b)) * (y^a)⁻¹
    group
  · refine ⟨-a-b,y^(-b),Or.inr ?_⟩
    change y^a * (x⁻¹ * y^b) = y^(-b) * (x * y^(-a-b))⁻¹ * (y^(-b))⁻¹
    group

private def exponentX : F →* Multiplicative ℤ :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (if i = 0 then 1 else 0)

private theorem exponent_word (w : Word) :
    (exponentX (FreeGroup.mk w)).toAdd = (w.count xLetter : ℤ) - w.count XLetter := by
  induction w with
  | nil => decide +kernel
  | cons a w ih =>
    rw [mk_cons,map_mul,toAdd_mul,ih]
    obtain ⟨i,b⟩ := a
    have single : (exponentX (FreeGroup.mk [(i,b)])).toAdd =
        (if i = 0 then (if b then 1 else -1) else 0 : ℤ) := by
      fin_cases i <;> cases b <;> decide +kernel
    rw [single]
    fin_cases i <;> cases b <;> simp [xLetter,XLetter] <;> omega

private theorem exponent_sign {u v : F} (cond : Conditions u v) (w : Word)
    (hw : SignedConj (FreeGroup.mk w) v) :
    (exponentX (FreeGroup.mk w)).toAdd = 1 ∨ (exponentX (FreeGroup.mk w)).toAdd = -1 := by
  have kill : exponentX (FreeGroup.mk f) = 1 := by decide +kernel
  have endpoint : (exponentX (FreeGroup.mk Cyclic13.outer.2)).toAdd = 1 := by decide +kernel
  have s := signed_trans (relator_image exponentX kill cond.2.1)
    (signed_symm (Candidate.AK3Nonconjugacy.signedConj_map exponentX hw))
  obtain ⟨c,plus | minus⟩ := s
  · left
    have e := congrArg Multiplicative.toAdd plus
    simp only [toAdd_mul,toAdd_inv,endpoint] at e
    omega
  · right
    have e := congrArg Multiplicative.toAdd minus
    simp only [toAdd_mul,toAdd_inv,endpoint] at e
    omega

/-- U がこの族に属するとき、V の共役・反転を含む任意の語表示に x または X が3文字以上必要。 -/
theorem three_x_letters {u v : F} (k : ℤ) (hu : SignedConj (b5*r3^k) u)
    (cond : Conditions u v) (w : Word) (hw : SignedConj (FreeGroup.mk w) v) :
    3 ≤ xLetters w := by
  have sign := exponent_sign cond w hw
  rw [exponent_word] at sign
  by_contra short
  have one : xLetters w = 1 := by unfold xLetters at *; omega
  obtain ⟨m,hm⟩ := one_x_form one
  exact family_excluded k m hu (signed_trans hm hw) cond

end AK3.E3ReturnQuestion.PowerFamilies
