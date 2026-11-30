import SecondMixQuestion
import Mathlib.Data.Nat.Factors

/-! 一般の三回帰還の最後の条件 M_b(v,f) を v = x^n y について分類する。 -/
namespace AK3.E3ReturnQuestion.TerminalPowers

open Verify AtomicSemantics Candidate.AK3AtomicInvariants
open MiddleQuotients SurvivingPivots Candidate.AK3TwoMix
open scoped commutatorElement

/-- y の指数和。 -/
def yDegree : F →* Multiplicative ℤ :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (if i = 0 then 0 else 1)

private theorem degree_sign {a c : F} (h : Modulo (pivot 4) a c) :
    (yDegree c).toAdd = (yDegree a).toAdd ∨ (yDegree c).toAdd = -(yDegree a).toAdd := by
  have kill : yDegree (pivot 4) = 1 := by decide +kernel
  obtain ⟨t,e | e⟩ := PrimitiveSlice.relator_image yDegree kill h
  · left; rw [e]; simp
  · right; rw [e]; simp

theorem first_degree {w u : F} (same : w/r3 ∈ AbelianKernelLifts.D)
    (h : Modulo (pivot 4) w u) : (yDegree u).toAdd = -1 ∨ (yDegree u).toAdd = 1 := by
  have kill : AbelianKernelLifts.D ≤ yDegree.ker := Subgroup.commutator_le.mpr fun a _ b _ =>
    show yDegree ⁅a,b⁆ = 1 by simp [commutatorElement_def]
  have eq : yDegree w = yDegree r3 := div_eq_one.mp (by rw [← map_div]; exact kill same)
  have f : (yDegree r3).toAdd = -1 := by decide +kernel
  simpa only [eq,f,neg_neg] using degree_sign h

theorem last_degree {v : F} (h : Modulo (pivot 4) v r3) :
    (yDegree v).toAdd = -1 ∨ (yDegree v).toAdd = 1 := by
  have f : (yDegree r3).toAdd = -1 := by decide +kernel
  simpa only [f,neg_neg] using degree_sign (signed_symm h)

private inductive Point (p : ℕ) where
  | base (z : ZMod p)
  | a (z : {z : ZMod p // z ≠ 0})
  | b (z : {z : ZMod p // z ≠ 0})
  | c (z : {z : ZMod p // z ≠ 0})

variable {p : ℕ} [Fact p.Prime]

private def translate (k : ZMod p) : Equiv.Perm (Point p) where
  toFun
    | .base z => .base (z+k)
    | .a z => .a z
    | .b z => .b z
    | .c z => .c z
  invFun
    | .base z => .base (z-k)
    | .a z => .a z
    | .b z => .b z
    | .c z => .c z
  left_inv z := by cases z <;> simp
  right_inv z := by cases z <;> simp

private def rotation (h : (2 : ZMod p) ≠ 0) : Equiv.Perm (Point p) where
  toFun
    | .base z => if hz : z = 0 then .base 0 else .a ⟨z,hz⟩
    | .a z => .b z
    | .b z => .c z
    | .c z => .base (z.1/2)
  invFun
    | .base z => if hz : z = 0 then .base 0 else .c ⟨z*2,mul_ne_zero hz h⟩
    | .a z => .base z.1
    | .b z => .a z
    | .c z => .b z
  left_inv z := by
    cases z with
    | base z => by_cases hz : z = 0 <;> simp [hz]
    | a z => rfl
    | b z => rfl
    | c z => simp [div_ne_zero z.2 h,h]
  right_inv z := by
    cases z with
    | base z => by_cases hz : z = 0 <;> simp [hz,h]
    | a z => simp [z.2]
    | b z => rfl
    | c z => rfl

private def model (h : (2 : ZMod p) ≠ 0) : F →* Equiv.Perm (Point p) :=
  FreeGroup.lift fun i => if i = 0 then translate 1 else rotation h

private theorem translate_add (i j : ZMod p) : translate (i+j) = translate i * translate j :=
  Equiv.ext fun z => by cases z <;> simp [translate,Equiv.Perm.mul_apply,add_assoc,add_comm i]

private def translations : Multiplicative (ZMod p) →* Equiv.Perm (Point p) where
  toFun z := translate z.toAdd
  map_one' := Equiv.ext fun z => by cases z <;> simp [translate]
  map_mul' i j := translate_add _ _

private theorem base_fourth (h : (2 : ZMod p) ≠ 0) (z : ZMod p) :
    (rotation h ^ 4) (.base z) = .base (z/2) := by
  by_cases hz : z = 0 <;> simp [pow_succ,Equiv.Perm.mul_apply,rotation,hz]

private theorem model_relation (h : (2 : ZMod p) ≠ 0) :
    translate 1 * rotation h ^ 4 = rotation h ^ 4 * translate 1 ^ 2 := by
  apply Equiv.ext
  intro z
  cases z with
  | base z =>
    simp only [Equiv.Perm.mul_apply,base_fourth,pow_two,translate,Equiv.coe_fn_mk]
    congr 1
    field_simp
    ring
  | a z | b z | c z =>
    simp [pow_succ,Equiv.Perm.mul_apply,translate,rotation,div_ne_zero z.2 h]

private theorem model_kills (h : (2 : ZMod p) ≠ 0) : model h (pivot 4) = 1 := by
  let a := translate (1 : ZMod p)
  let t := rotation h
  have rel : a*t^4 = t^4*a^2 := model_relation h
  have swap : a^2 = (t^4)⁻¹*a*t^4 := by
    calc
      _ = (t^4)⁻¹*(t^4*a^2) := by group
      _ = _ := by rw [← rel]; group
  change (model h) _ = 1
  simp only [pivot,map_mul,map_pow,map_zpow,map_inv]
  change a^2 * (t⁻¹)^(4 : ℤ) * a⁻¹ * t^(4 : ℤ) = 1
  rw [swap]
  group

private theorem model_xpow (h : (2 : ZMod p) ≠ 0) {n : ℤ} (dvd : (p : ℤ) ∣ n) :
    model h (x^n) = 1 := by
  rw [map_zpow]
  change translations (Multiplicative.ofAdd (1 : ZMod p)) ^ n = 1
  rw [← map_zpow]
  rw [← map_one (translations (p := p))]
  congr 1
  apply Multiplicative.toAdd.injective
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr dvd

private theorem xy_free (h : (2 : ZMod p) ≠ 0) (z : Point p) : model h (x*y) z ≠ z := by
  change (translate 1) (rotation h z) ≠ z
  cases z with
  | base z => by_cases hz : z = 0 <;> simp [translate,rotation,hz]
  | a z | b z | c z => simp [translate,rotation]

private theorem fixed_obstruction {A : Type*} {s t : Equiv.Perm A}
    {a : A} (fixed : s a = a) (free : ∀ z, t z ≠ z) : ¬ SignedConj s t := by
  have fi : s⁻¹ a = a := s.injective (s.apply_symm_apply a |>.trans fixed.symm)
  rintro ⟨k,eq | eq⟩
  · apply free (k a)
    simp only [eq,Equiv.Perm.mul_apply,Equiv.Perm.inv_def,Equiv.symm_apply_apply,fixed]
  · apply free (k a)
    simpa only [eq,Equiv.Perm.mul_apply,Equiv.Perm.inv_def,Equiv.symm_apply_apply] using congrArg k fi

/-- n の奇素因数 p を使い、4p−3 点で最後の条件を除外する。 -/
theorem odd_factor {n : ℤ} (p : ℕ) (prime : p.Prime) (odd : p ≠ 2) (dvd : (p : ℤ) ∣ n) :
    ¬ Modulo (pivot 4) (x^n*y) r3 := by
  let : Fact p.Prime := ⟨prime⟩
  have h : (2 : ZMod p) ≠ 0 := by
    have hh : ¬ p ∣ 2 := fun hd => odd ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left prime.ne_one)
    simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr hh
  intro test
  have obs := PrimitiveSlice.relator_image (model h) (model_kills h) (signed_trans test (signed_symm SecondMixQuestion.xy_at_pivot))
  rw [map_mul,model_xpow h dvd,one_mul] at obs
  exact fixed_obstruction (a := Point.base 0) (s := model h y) (by simp [model,y,rotation])
    (xy_free h) obs

private def signModel : F →* Equiv.Perm (Fin 7) := FreeGroup.lift fun i =>
  if i = 0 then Equiv.addRight 1 else [1,5,2,3,4,6].formPerm

private theorem negative_one : ¬ Modulo (pivot 4) (x^(-1 : ℤ)*y) r3 := by
  have kill : signModel (pivot 4) = 1 := Equiv.ext (by decide +kernel)
  have sixth : signModel (x^(-1 : ℤ)*y)^6 = 1 := Equiv.ext (by decide +kernel)
  have survives : signModel r3 ^ 6 ≠ 1 := fun e =>
    (by decide +kernel : (signModel r3^6) (0 : Fin 7) ≠ 0) (DFunLike.congr_fun e 0)
  exact fun h => FirstConjugacy.separated_by_power sixth survives (PrimitiveSlice.relator_image signModel kill h)

/-- b₄ を消すと y⁻⁴ で共役することで x の指数を2倍にできる。 -/
theorem double_iff (n : ℤ) : Modulo (pivot 4) (x^(2*n)*y) r3 ↔ Modulo (pivot 4) (x^n*y) r3 := by
  let q := quotientMap (pivot 4)
  let a := q x
  let t := (q y)^(4 : ℤ)
  have rel : a^2 * t⁻¹ * a⁻¹ * t = 1 := by
    have killed : q (x^2 * y^(-(4 : ℤ)) * x⁻¹ * y^(4 : ℤ)) = 1 := quotientMap_relator (pivot 4)
    simpa only [map_mul,map_pow,map_zpow,map_inv,zpow_neg] using killed
  have step : a^2 = t⁻¹*a*t := by
    calc
      _ = (a^2*t⁻¹*a⁻¹*t)*(t⁻¹*a*t) := by group
      _ = _ := by rw [rel,one_mul]
  have eq : SignedConj (q (x^n*y)) (q (x^(2*n)*y)) := by
    refine ⟨t⁻¹,Or.inl ?_⟩
    simp only [map_mul,map_zpow,zpow_mul]
    change (a^(2 : ℤ))^n * q y = t⁻¹ * (a^n*q y) * (t⁻¹)⁻¹
    have twice : a^(2 : ℤ) = t⁻¹*a*(t⁻¹)⁻¹ := by simpa using step
    rw [twice,conj_zpow]
    dsimp [t]
    group
  exact ⟨signed_trans eq,signed_trans (signed_symm eq)⟩

private theorem iterate_iff (k : ℕ) (n : ℤ) :
    Modulo (pivot 4) (x^(2^k*n)*y) r3 ↔ Modulo (pivot 4) (x^n*y) r3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (2 : ℤ)^(k+1)*n = 2*(2^k*n) by ring, double_iff]
    exact ih

/-- 最後の商で x^n y が f と符号付き共役になる整数は正の2冪に限り、すべて実現する。 -/
theorem terminal_iff (n : ℤ) :
    Modulo (pivot 4) (x^n*y) r3 ↔ ∃ k : ℕ, n = (2 : ℤ)^k := by
  constructor
  · intro test
    rcases n.natAbs.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨k,h⟩ | ⟨p,prime,dvd,hodd⟩
    · rcases Int.natAbs_eq_iff.mp h with pos | neg
      · exact ⟨k,by exact_mod_cast pos⟩
      · have bad : n = (2 : ℤ)^k*(-1) := by simpa using neg
        rw [bad] at test
        exact (negative_one ((iterate_iff k (-1)).mp test)).elim
    · exact (odd_factor p prime (by rintro rfl; exact (by decide : ¬ Odd 2) hodd)
        (Int.natCast_dvd.mpr dvd) test).elim
  · rintro ⟨k,rfl⟩
    simpa using (iterate_iff k 1).mpr (by simpa using SecondMixQuestion.xy_at_pivot)

/-- 共役または反転で代表を選び直しても、最後の条件は同じ。 -/
theorem signed_terminal_iff {v : F} {n : ℤ} (hv : SignedConj v (x^n*y)) :
    Modulo (pivot 4) v r3 ↔ ∃ k : ℕ, n = (2 : ℤ)^k := by
  have h := Candidate.AK3Nonconjugacy.signedConj_map (quotientMap (pivot 4)) hv
  exact (Iff.intro (signed_trans (signed_symm h)) (signed_trans h)).trans (terminal_iff n)

end AK3.E3ReturnQuestion.TerminalPowers
