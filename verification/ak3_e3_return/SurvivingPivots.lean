import UnrestrictedPaths
import ThreeGaps

/-! f を消す商での一段の像と、両端の第二語を使う経路の持ち上げ。 -/
namespace AK3.E3ReturnQuestion.SurvivingPivots

open Verify AtomicSemantics Candidate.AK3AtomicInvariants Candidate.AK3TwoMix
open MiddleQuotients UnrestrictedPaths

abbrev B := RelatorQuotient r3
abbrev q : F →* B := quotientMap r3
abbrev NormalWord {G : Type*} [Group G] (g : G) := Subgroup.normalClosure ({g} : Set G)

def pivot (j : ℤ) : F := x^2 * y^(-j) * x⁻¹ * y^j

private theorem collapse {G : Type*} [Group G] (A Y : G) (j : ℤ)
    (transport : ∀ n : ℤ, A⁻¹ * Y^(3*n) * A = Y^(4*n))
    (killed : A^2 * Y^(-j) * A⁻¹ * Y^j = 1) : A = 1 ∧ Y = 1 := by
  have double : A^2 = Y^(-j) * A * Y^j := by
    calc
      A^2 = (A^2 * Y^(-j) * A⁻¹ * Y^j) * (Y^(-j) * A * Y^j) := by group
      _ = _ := by rw [killed,one_mul]
  have t3 : A⁻¹ * Y^(9:ℤ) * A = Y^(12:ℤ) := transport 3
  have t4 : A⁻¹ * Y^(12:ℤ) * A = Y^(16:ℤ) := transport 4
  have twice : (A^2)⁻¹ * Y^(9:ℤ) * A^2 = Y^(16:ℤ) := by
    calc
      _ = A⁻¹ * (A⁻¹ * Y^(9:ℤ) * A) * A := by simp [pow_two,mul_assoc]
      _ = _ := by rw [t3,t4]
  have once : (A^2)⁻¹ * Y^(9:ℤ) * A^2 = Y^(12:ℤ) := by
    rw [double]
    calc
      _ = Y^(-j) * (A⁻¹ * Y^(9:ℤ) * A) * Y^j := by group
      _ = _ := by rw [t3]; group
  have four : Y^(4:ℤ) = 1 := by
    calc
      _ = (Y^(12:ℤ))⁻¹ * Y^(16:ℤ) := by group
      _ = _ := by rw [← twice,once,inv_mul_cancel]
  have three : Y^(3:ℤ) = 1 := by
    have tr : A⁻¹ * Y^(3:ℤ) * A = Y^(4:ℤ) := transport 1
    rw [four] at tr
    calc
      _ = A * (A⁻¹ * Y^(3:ℤ) * A) * A⁻¹ := by group
      _ = _ := by rw [tr]; simp
  have one : Y = 1 := by
    calc
      _ = (Y^(3:ℤ))⁻¹ * Y^(4:ℤ) := by group
      _ = _ := by rw [three,four]; simp
  simp [one,pow_two] at double
  exact ⟨double,one⟩

/-- b_j は任意の整数 j について B を正規生成する。 -/
theorem pivot_generates (j : ℤ) : NormalWord (q (pivot j)) = ⊤ := by
  let N := NormalWord (q (pivot j))
  let h := QuotientGroup.mk' N
  let p := h.comp q
  have tr (n : ℤ) : (p x)⁻¹ * (p y)^(3*n) * p x = (p y)^(4*n) := by
    simpa only [map_mul,map_inv,map_zpow,MonoidHom.comp_apply,p] using congrArg h (ThreeGaps.transport n)
  have zero : h (q (pivot j)) = 1 := (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Set.mem_singleton _))
  change p (pivot j) = 1 at zero
  simp only [pivot,map_mul,map_inv,map_zpow,map_pow] at zero
  obtain ⟨hx,hy⟩ := collapse (p x) (p y) j tr zero
  have trivial : p = 1 := FreeGroup.ext_hom _ _ (by
    intro i; fin_cases i
    · exact hx
    · exact hy)
  apply (Subgroup.eq_top_iff' N).mpr
  intro z
  obtain ⟨w,rfl⟩ := (QuotientGroup.mk'_surjective (RelatorClosure r3)) z
  apply (QuotientGroup.eq_one_iff _).mp
  change p w = 1
  rw [trivial,MonoidHom.one_apply]

private theorem image_normal (b : F) : (RelatorClosure b).map q = NormalWord (q b) := by
  simpa only [Set.image_singleton] using
    Subgroup.map_normalClosure ({b} : Set F) q (QuotientGroup.mk'_surjective _)

/-- 指定した B の元に着地できるかを、B でさらに q(b) を消した商で判定する。 -/
theorem next_image_iff (a b : F) (z : B) :
    (∃ c : F, Modulo b a c ∧ q c = z) ↔
    let h := QuotientGroup.mk' (NormalWord (q b))
    SignedConj (h (q a)) (h z) := by
  let h := QuotientGroup.mk' (NormalWord (q b))
  have kill : (h.comp q) b = 1 := (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Set.mem_singleton _))
  change _ ↔ SignedConj (h (q a)) (h z)
  constructor
  · rintro ⟨c,ac,rfl⟩
    exact PrimitiveSlice.relator_image (h.comp q) kill ac
  · rintro ⟨g,conjEq⟩
    obtain ⟨g₀,rfl⟩ := (QuotientGroup.mk'_surjective _) g
    obtain ⟨w,rfl⟩ := (QuotientGroup.mk'_surjective (RelatorClosure r3)) g₀
    have liftSeed (v : F) (ok : Modulo b a v) (eq : h z = h (q v)) :
        ∃ c : F, Modulo b a c ∧ q c = z := by
      have mem : (q v)⁻¹ * z ∈ (RelatorClosure b).map q := by
        rw [image_normal]
        apply (QuotientGroup.eq_one_iff _).mp
        change h ((q v)⁻¹*z) = 1
        rw [map_mul,map_inv,eq,inv_mul_cancel]
      obtain ⟨k,hk,ek⟩ := Subgroup.mem_map.mp mem
      have ek' : quotientMap b k = 1 := (QuotientGroup.eq_one_iff _).mpr hk
      refine ⟨v*k,?_,by rw [map_mul,ek,mul_inv_cancel_left]⟩
      simpa only [Modulo,map_mul,ek',mul_one] using ok
    rcases conjEq with pos | neg
    · apply liftSeed (w*a*w⁻¹)
      · exact ⟨quotientMap b w,Or.inl (by simp)⟩
      · simp only [map_mul q,map_inv q,map_mul h,map_inv h]
        exact pos
    · apply liftSeed (w*a⁻¹*w⁻¹)
      · exact ⟨quotientMap b w,Or.inr (by simp)⟩
      · simp only [map_mul q,map_inv q,map_mul h,map_inv h]
        exact neg

/-- B を正規生成する b を使えば、任意の指定した像 z に届く実際の自由群の一段がある。 -/
theorem any_next {b : F} (gen : NormalWord (q b) = ⊤) (a : F) (z : B) :
    ∃ c : F, Modulo b a c ∧ q c = z := by
  apply (next_image_iff ..).mpr
  let h := QuotientGroup.mk' (NormalWord (q b))
  have vanishes (t : B) : h t = 1 := (QuotientGroup.eq_one_iff _).mpr (by rw [gen]; trivial)
  change SignedConj (h (q a)) (h z)
  rw [vanishes,vanishes]
  exact signed_refl _

end AK3.E3ReturnQuestion.SurvivingPivots
