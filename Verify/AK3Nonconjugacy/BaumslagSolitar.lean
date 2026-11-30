import Verify.AK3AtomicInvariants
import Mathlib.GroupTheory.HNNExtension

namespace Candidate.AK3Nonconjugacy
open Verify Candidate.AK3AtomicInvariants Multiplicative

abbrev Base := Multiplicative ℤ

def scale (m : ℤ) : Base →* Base where
  toFun g := ofAdd (m * toAdd g)
  map_one' := by simp
  map_mul' g h := by simp [mul_add]

theorem scale_injective {m : ℤ} (hm : m ≠ 0) : Function.Injective (scale m) := by
  intro a b h
  have he : m * toAdd a = m * toAdd b := congrArg toAdd h
  have hab : toAdd a = toAdd b := mul_left_cancel₀ hm he
  exact congrArg (ofAdd : ℤ → Base) hab

abbrev A : Subgroup Base := (scale 3).range
abbrev B : Subgroup Base := (scale 4).range

noncomputable def scaleThree : Base ≃* A := MonoidHom.ofInjective (scale_injective (by norm_num : (3:ℤ) ≠ 0))
noncomputable def scaleFour : Base ≃* B := MonoidHom.ofInjective (scale_injective (by norm_num : (4:ℤ) ≠ 0))
noncomputable def phi : A ≃* B := scaleThree.symm.trans scaleFour
abbrev H := HNNExtension Base A B phi
noncomputable def t : H := HNNExtension.t
noncomputable def base (z : ℤ) : H := HNNExtension.of (ofAdd z : Base)

@[simp] theorem base_zero : base 0 = 1 := by simp [base]
theorem base_add (a b : ℤ) : base (a+b) = base a * base b := by simp [base]
@[simp] theorem base_neg (a : ℤ) : base (-a) = (base a)⁻¹ := by simp [base]
theorem base_nat_mul (a : ℤ) (n : ℕ) : base ((n:ℤ)*a) = base a ^ n := by
  change HNNExtension.of (ofAdd ((n:ℤ)*a) : Base) = (HNNExtension.of (ofAdd a : Base) : H) ^ n
  rw [← map_pow]
  exact congrArg HNNExtension.of (by simpa only [nsmul_eq_mul] using (ofAdd_nsmul n a))
theorem base_int_mul (a n : ℤ) : base (n*a) = base a ^ n := by
  change HNNExtension.of (ofAdd (n*a) : Base) = (HNNExtension.of (ofAdd a : Base) : H) ^ n
  rw [← map_zpow]
  exact congrArg HNNExtension.of (by simpa [zsmul_eq_mul] using (ofAdd_zsmul n a))

@[simp] theorem base_one_pow (n : ℕ) : base 1 ^ n = base (n:ℤ) := by
  simpa using (base_nat_mul 1 n).symm
@[simp] theorem base_one_zpow (n : ℤ) : base 1 ^ n = base n := by
  simpa using (base_int_mul 1 n).symm

theorem phi_scale (g : Base) : phi (scaleThree g) = scaleFour g := by simp [phi]
theorem relation (z : ℤ) : t * base (3*z) * t⁻¹ = base (4*z) := by
  have h := HNNExtension.equiv_eq_conj (φ := phi) (scaleThree (ofAdd z))
  rw [phi_scale] at h
  change HNNExtension.of (scale 4 (ofAdd z)) =
    HNNExtension.t * HNNExtension.of (scale 3 (ofAdd z)) * HNNExtension.t⁻¹ at h
  exact h.symm

noncomputable def image : F →* H := FreeGroup.lift (fun i : Fin 2 => if i = 0 then t⁻¹ else base 1)
@[simp] theorem image_x : image x = t⁻¹ := by simp [image, x]
@[simp] theorem image_y : image y = base 1 := by simp [image, y]
@[simp] theorem image_r3 : image r3 = 1 := by
  have hr := relation 1
  norm_num at hr
  simp only [r3, X, Y, map_mul, map_inv, map_pow, image_x, image_y, inv_inv]
  rw [inv_pow, base_one_pow, base_one_pow]
  norm_num at hr ⊢
  rw [hr]
  simp

noncomputable def factor : RelatorQuotient r3 →* H :=
  QuotientGroup.lift (RelatorClosure r3) image (by
    apply Subgroup.normalClosure_le_normal
    intro w hw
    rcases Set.mem_singleton_iff.mp hw with rfl
    exact image_r3)

@[simp] theorem factor_quotient (w : F) : factor (quotientMap r3 w) = image w := rfl

theorem image_b5 : image b5 = t⁻¹ * t⁻¹ * base (-5) * t * base 5 := by
  simp [b5, X, Y, inv_pow, pow_two, mul_assoc]

theorem image_ak (k : ℤ) : image (ak k) = t⁻¹ * base (-k) := by
  simp [ak]

end Candidate.AK3Nonconjugacy
