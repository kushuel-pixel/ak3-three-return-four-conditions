import UnrestrictedPaths

/-! f を消す有限像では、x 指数和 1 の任意の語が x の共役になる。 -/
namespace AK3.E3ReturnQuestion.FiniteImagesOfF

open Verify AtomicSemantics Candidate.AK3AtomicInvariants

variable {H : Type*} [Group H]

private theorem relation (h : F →* H) (kill : h r3 = 1) :
    h x * h y^4 * (h x)⁻¹ = h y^3 := by
  simp only [r3,X,Y,map_mul,map_inv,map_pow,inv_pow,mul_inv_eq_one] at kill
  rw [← kill]
  group

private theorem transport {A B : H} (rel : A * B^4 * A⁻¹ = B^3) (j : ℤ) :
    B^(3*j) * A = A * B^(4*j) := by
  have eq := congrArg (fun g => g^j) rel
  rw [conj_zpow] at eq
  rw [← zpow_natCast B 4,← zpow_natCast B 3] at eq
  rw [← zpow_mul,← zpow_mul] at eq
  norm_num only [Nat.cast_ofNat] at eq
  rw [← eq]; group

/-- y の位数が有限なら、3乗と4乗の位数の一致から 3 と 4 の両方が可逆になる。 -/
private theorem coprime {A B : H} (rel : A * B^4 * A⁻¹ = B^3) (fin : IsOfFinOrder B) :
    Nat.Coprime 3 (orderOf B) ∧ Nat.Coprime 4 (orderOf B) := by
  have eq : orderOf (B^3) = orderOf (B^4) := by
    rw [← rel]; exact (MulAut.conj A).orderOf_eq _
  let n := orderOf B
  have cancel (i : ℕ) (hi : i ≠ 0) : orderOf (B^i) * n.gcd i = n := by
    rw [orderOf_pow' _ hi]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have three := cancel 3 (by decide)
  rw [eq] at three
  have pos : 0 < orderOf (B^4) := orderOf_pos_iff.mpr fin.pow
  have same := Nat.mul_left_cancel pos (three.trans (cancel 4 (by decide)).symm)
  have dvd3 := Nat.gcd_dvd_right n 3
  have dvd4 := Nat.gcd_dvd_right n 4
  rw [← same] at dvd4
  have one : n.gcd 3 = 1 := Nat.eq_one_of_dvd_one (Nat.dvd_gcd dvd3 dvd4)
  exact ⟨(Nat.gcd_comm 3 n).trans one,(Nat.gcd_comm 4 n).trans (same.symm.trans one)⟩

private theorem change_exponent {B : H} {n : ℕ} (co : n.Coprime (orderOf B)) (i : ℤ) :
    ∃ j : ℤ, B^i = B^((n:ℤ)*j) := by
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime co
  refine ⟨(m:ℤ)*i,?_⟩
  rw [← mul_assoc,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,hm]

/-- 任意の語は、有限像で x の指数和だけを残した形に書ける。 -/
theorem normal_form (h : F →* H) (kill : h r3 = 1) (fin : IsOfFinOrder (h y)) (w : F) :
    ∀ i : ℤ, ∃ j : ℤ, h y^i * h w = h x^(chi w) * h y^j := by
  have rel := relation h kill
  obtain ⟨co3,co4⟩ := coprime rel fin
  induction w using FreeGroup.induction_on with
  | one => intro i; exact ⟨i,by simp⟩
  | of g =>
    fin_cases g
    · change ∀ i : ℤ, ∃ j : ℤ, h y^i * h x = h x^(chi x) * h y^j
      intro i
      obtain ⟨j,eq⟩ := change_exponent co3 i
      exact ⟨4*j,by simpa [eq] using transport rel j⟩
    · change ∀ i : ℤ, ∃ j : ℤ, h y^i * h y = h x^(chi y) * h y^j
      intro i; exact ⟨i+1,by simp [zpow_add]⟩
  | inv_of g _ =>
    fin_cases g
    · change ∀ i : ℤ, ∃ j : ℤ, h y^i * h x⁻¹ = h x^(chi x⁻¹) * h y^j
      intro i
      obtain ⟨j,eq⟩ := change_exponent co4 i
      refine ⟨3*j,?_⟩
      simp only [map_inv,chi_inv,chi_x,zpow_neg_one,eq]
      have tr := congrArg (fun v => (h x)⁻¹ * v * (h x)⁻¹) (transport rel j)
      simpa [mul_assoc] using tr.symm
    · change ∀ i : ℤ, ∃ j : ℤ, h y^i * h y⁻¹ = h x^(chi y⁻¹) * h y^j
      intro i; exact ⟨i-1,by simp [zpow_sub]⟩
  | mul u v ihu ihv =>
    intro i
    obtain ⟨j,hj⟩ := ihu i
    obtain ⟨k,hk⟩ := ihv j
    exact ⟨k,by rw [map_mul,← mul_assoc,hj,mul_assoc,hk,chi_mul,zpow_add,mul_assoc]⟩

/-- 共役元も y の冪に取れる。群全体には有限性を仮定しない。 -/
theorem conjugate_to_x (h : F →* H) (kill : h r3 = 1) (fin : IsOfFinOrder (h y))
    {w : F} (exp : chi w = 1) : ∃ j : ℤ, h y^j * h x * (h y^j)⁻¹ = h w := by
  obtain ⟨m,hm⟩ := normal_form h kill fin w 0
  simp only [zpow_zero,one_mul,exp,zpow_one] at hm
  refine ⟨3*m,?_⟩
  rw [transport (relation h kill),hm,mul_assoc,← zpow_neg,← zpow_add]
  congr 2
  ring

/-- 無制限の語を許しても、f を消すどの有限表現でも S と E₃ の第二語は共役。 -/
theorem endpoints [Finite H] (h : F →* H) (kill : h r3 = 1) :
    IsConj (h (evalState S).2) (h (evalState E3).2) := by
  have test {w : F} (exp : chi w = 1) : IsConj (h x) (h w) := by
    obtain ⟨j,hj⟩ := conjugate_to_x h kill (isOfFinOrder_of_finite _) exp
    exact isConj_iff.mpr ⟨_,hj⟩
  exact (test (w := (evalState S).2) (by decide +kernel)).symm.trans
    (test (w := (evalState E3).2) (by decide +kernel))

/-- f を消した商そのものでは、同じ二語は反転を許しても共役にならない。 -/
theorem endpoints_in_quotient :
    ¬ MiddleQuotients.Modulo r3 (evalState S).2 (evalState E3).2 := by
  let q := quotientMap r3
  have eqS : (evalState S).2 = b5 := by decide +kernel
  have eqE : (evalState E3).2 = x^2 * Y^4 * X * y^4 := by decide +kernel
  have rel := relation q (quotientMap_relator _)
  have adj : q x * ((q y)^4)⁻¹ * (q x)⁻¹ = ((q y)^3)⁻¹ := by
    simpa [mul_assoc] using congrArg Inv.inv rel
  have target : q (evalState E3).2 = q (ak (-1)) := by
    rw [eqE]
    simp only [X,Y,ak,map_mul,map_inv,map_pow,inv_pow,neg_neg,zpow_one]
    calc
      _ = q x * (q x * ((q y)^4)⁻¹ * (q x)⁻¹) * (q y)^4 := by simp [pow_two,mul_assoc]
      _ = _ := by rw [adj]; group
  change ¬ SignedConj (q (evalState S).2) (q (evalState E3).2)
  rw [eqS,target]
  exact Candidate.AK3Nonconjugacy.quotient_not_signedConj (-1)

/-- f の正規閉包内の語をいくつ使っても、両端の第二語は照合できない。 -/
theorem no_connection_through_kernel :
    ¬ Relation.ReflTransGen (UnrestrictedPaths.ThroughKernel r3) (evalState S).2 (evalState E3).2 := by
  rw [UnrestrictedPaths.through_kernel_iff]
  exact endpoints_in_quotient

end AK3.E3ReturnQuestion.FiniteImagesOfF
