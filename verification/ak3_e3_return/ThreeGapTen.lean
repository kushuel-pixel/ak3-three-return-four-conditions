import ThreeGapCertificates

/-! 長さ10の V = x² y⁻⁴ x⁻¹ y³ について、三項分解の持ち上げと
二つの交差条件を調べる。逆向きの障害は指数の合同類全体に及ぶ。 -/
namespace AK3.E3ReturnQuestion.ThreeGapTen

open Verify AtomicSemantics Candidate.AK3AtomicInvariants Candidate.AK3TwoMix
open ThreeGapCertificates ThreeGaps MiddleQuotients TwoSidedD PrimitiveSlice

abbrev v := gapWord 0 (-4) 3

/-- f の巡回移動が x に一個付いた語なので、f=1 の商では V=x。 -/
theorem word_identity : v = x * ((x⁻¹*y^3)⁻¹ * r3 * (x⁻¹*y^3)) := by decide +kernel

theorem projected_v : quotientMap r3 v = quotientMap r3 x := by
  rw [word_identity]
  simp [quotientMap_relator]

private abbrev Perm7 := Equiv.Perm (Fin 7)

private def reverseMap : F →* Perm7 := PowerFamilies.model
  (([1,2,5] : List (Fin 7)).formPerm * ([3,6,4] : List (Fin 7)).formPerm)
  (([0,1,2,3,4,5,6] : List (Fin 7)).formPerm)

private theorem exact_order {G : Type*} [Group G] {t : G} {n : ℕ} (pos : 0 < n)
    (h : t^n = 1 ∧ ∀ j : Fin n, 0 < j.val → t^j.val ≠ 1) : orderOf t = n :=
  (orderOf_eq_iff pos).mpr ⟨h.1,fun m hm => h.2 ⟨m,hm⟩⟩

private theorem signed_order {G : Type*} [Group G] {u w : G} (h : SignedConj u w) :
    orderOf w = orderOf u := by
  obtain ⟨g,h | h⟩ := h
  · rw [h]
    exact (MulAut.conj g).orderOf_eq u
  · rw [h,← orderOf_inv u]
    exact (MulAut.conj g).orderOf_eq u⁻¹

/-- U=s を消す7点表現での位数。 -/
theorem forward_orders : sevenPointMap b5 = 1 ∧ orderOf (sevenPointMap v) = 10 ∧
    orderOf (sevenPointMap r3) = 12 := by
  refine ⟨by decide +kernel, exact_order (by decide) ?_, exact_order (by decide) ?_⟩ <;>
    decide +kernel

theorem forward_excluded : ¬ Modulo b5 r3 v := by
  intro h
  have e := signed_order (relator_image sevenPointMap forward_orders.1 h)
  rw [forward_orders.2.1,forward_orders.2.2] at e
  contradiction

/-- V を消す別の7点表現。U の像の位数は k=0,1,2 の順に 4,4,2。 -/
theorem reverse_orders : reverseMap v = 1 ∧ orderOf (reverseMap r3) = 3 ∧
    orderOf (reverseMap b5) = 4 ∧ orderOf (reverseMap (b5*r3)) = 4 ∧
    orderOf (reverseMap (b5*r3^2)) = 2 := by
  refine ⟨by decide +kernel,?_,?_,?_,?_⟩ <;> apply exact_order (by decide) <;> decide +kernel

private theorem gap_vanishes {a b c : ℤ} (ha : a%7 = 0) (hb : b%7 = 3) (hc : c%7 = 3) :
    reverseMap (gapWord a b c) = 1 := by
  have hy : reverseMap y ^ 7 = 1 := by decide +kernel
  have rem (z : ℤ) : reverseMap y ^ z = reverseMap y ^ (z % 7) := PowerFamilies.periodic hy z
  simp only [gapWord,map_mul,map_zpow,map_inv,rem a,rem b,rem c,ha,hb,hc]
  decide +kernel

/-- 同じ7点表現で V が消え、U の位数はどの k でも f の位数と異なる。 -/
theorem reverse_excluded (k : ℤ) {a b c : ℤ} (ha : a%7 = 0) (hb : b%7 = 3) (hc : c%7 = 3) :
    ¬ Modulo (gapWord a b c) r3 (b5*r3^k) := by
  intro h
  obtain ⟨_,hf,hs,h1,h2⟩ := reverse_orders
  have eq := signed_order (relator_image reverseMap (gap_vanishes ha hb hc) h)
  have period : reverseMap r3 ^ 3 = 1 := by decide +kernel
  rw [hf,map_mul,map_zpow,PowerFamilies.periodic period k] at eq
  change orderOf (reverseMap b5 * reverseMap r3 ^ (k % 3)) = 3 at eq
  have residues : k%3 = 0 ∨ k%3 = 1 ∨ k%3 = 2 := by omega
  rcases residues with z | z | z
  · rw [z,zpow_zero,mul_one,hs] at eq
    exact (by decide : (4 : ℕ) ≠ 3) eq
  · rw [z,zpow_one,← map_mul,h1] at eq
    exact (by decide : (4 : ℕ) ≠ 3) eq
  · rw [z,show (2:ℤ) = ((2:ℕ):ℤ) by rfl,zpow_natCast,← map_pow,← map_mul,h2] at eq
    exact (by decide : (2 : ℕ) ≠ 3) eq

/-- 指定した指数の合同類では、三回の第一行右乗算をつなぐ共通の D は存在しない。 -/
theorem no_common_d (k : ℤ) {a b c : ℤ} (ha : a%7 = 0) (hb : b%7 = 3)
    (hc : c%7 = 3) (d : Word) : ¬ Fits (b5*r3^k).toWord d (gapWord a b c).toWord := by
  intro fit
  have cond := (exists_fit_iff _ _ FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord).mp ⟨d,fit⟩
  simp only [FreeGroup.mk_toWord] at cond
  exact reverse_excluded k ha hb hc ((conditions_iff k a b c).mp cond).2.2

private def m := x*y^9
private def residualLength (r w : F) (fs : List Factor) :=
  (FreeGroup.reduceCyclically ((copies r fs)⁻¹*w).toWord).length

/-- 三つの共役語をそのまま使ったときと、順方向の第三の共役語を一度変えたときの長さ。 -/
theorem residual_lengths :
    residualLength b5 v [(m⁻¹,true),(m⁻¹*x⁻¹,false),(m⁻¹*y^3*x⁻¹,true)] = 67 ∧
    residualLength b5 v [(m⁻¹,true),(m⁻¹*x⁻¹,false),(y^(-5:ℤ)*x⁻¹*x⁻¹,true)] = 49 ∧
    residualLength v b5 [(1,true),(1,true),(y^(-5:ℤ),false)] = 23 ∧
    (FreeGroup.reduceCyclically r3.toWord).length = 9 := by decide +kernel

/-- 共役語をそのまま使うか、一か所に f または f⁻¹ を挿入する。
自由簡約後に同じ語になる選択は一つに数える。 -/
private def insertions (g : F) : List F :=
  let w := g.toWord
  (g :: (do
    let i ← List.range (w.length + 1)
    let r ← [r3,r3⁻¹]
    pure (FreeGroup.mk (w.take i) * r * FreeGroup.mk (w.drop i)))).eraseDups

private def scan (r w : F) (a b c : Factor) : ℕ × Option ℕ :=
  let lengths := do
    let g ← insertions a.1
    let h ← insertions b.1
    let j ← insertions c.1
    pure (residualLength r w [(g,a.2),(h,b.2),(j,c.2)])
  (lengths.length, lengths.min?)

/-- info: [(17825, some 49), (117, some 23)] -/
#guard_msgs in
#eval [scan b5 v (m⁻¹,true) (m⁻¹*x⁻¹,false) (m⁻¹*y^3*x⁻¹,true),
       scan v b5 (1,true) (1,true) (y^(-5:ℤ),false)]

end AK3.E3ReturnQuestion.ThreeGapTen
