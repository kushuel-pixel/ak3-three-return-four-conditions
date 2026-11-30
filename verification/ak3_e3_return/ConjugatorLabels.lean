import AbelianKernelLifts
import Mathlib.GroupTheory.SemidirectProduct

/-! K/[K,K] における g f g⁻¹ の共役語を、F/K 上の整数値関数で読み取る。 -/
namespace AK3.E3ReturnQuestion.ConjugatorLabels

open Verify Candidate.AK3AtomicInvariants
open SurvivingPivots AbelianKernelLifts
open scoped commutatorElement Classical

noncomputable section

private abbrev Values := B → Multiplicative ℤ

/-- 商群上の関数の左移動。 -/
private def shift : B →* MulAut Values where
  toFun g :=
    { toFun := fun v z => v (g⁻¹*z)
      invFun := fun v z => v (g*z)
      left_inv := fun v => by funext z; simp
      right_inv := fun v => by funext z; simp
      map_mul' := fun _ _ => rfl }
  map_one' := by ext v z; change v ((1:B)⁻¹*z) = v z; simp
  map_mul' g h := by ext v z; change v ((g*h)⁻¹*z) = v (h⁻¹*(g⁻¹*z)); simp [mul_assoc]

private abbrev W := Values ⋊[shift] B
private abbrev L : Values →* W := SemidirectProduct.inl
private abbrev R : B →* W := SemidirectProduct.inr

private def pin (z : B) : Multiplicative ℤ := by
  classical exact Multiplicative.ofAdd (if z = 1 then 1 else 0)

private def track : F →* W := FreeGroup.lift fun i => if i = 0 then R (q x) * L pin else R (q y)

private theorem track_x : track x = R (q x) * L pin := by simp [track,x]
private theorem track_y : track y = R (q y) := by simp [track,y]

private theorem position (w : F) : (track w).right = q w := by
  have eq : SemidirectProduct.rightHom.comp track = q := FreeGroup.ext_hom _ _ (by
    intro i
    fin_cases i <;> simp [track,x,y])
  exact DFunLike.congr_fun eq w

private theorem inl_of_mem {k : F} (hk : k ∈ K) : track k = L (track k).left := by
  apply SemidirectProduct.ext
  · rfl
  · exact (position k).trans ((QuotientGroup.eq_one_iff _).mpr hk)

private theorem kills_derived : D ≤ track.ker := by
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  change track ⁅a,b⁆ = 1
  rw [map_commutatorElement, inl_of_mem ha,inl_of_mem hb,← map_commutatorElement]
  simp [commutatorElement_def]

private abbrev u : B := (q y)^4

private theorem rel : (q x)⁻¹ * (q y)^3 * q x = u := by
  simpa using ThreeGaps.transport 1

private theorem u_ne_one : u ≠ 1 := by
  intro eq
  have h : Candidate.AK3Nonconjugacy.base 4 = Candidate.AK3Nonconjugacy.base 0 := by
    simpa [u] using congrArg Candidate.AK3Nonconjugacy.factor eq
  have z := HNNExtension.of_injective Candidate.AK3Nonconjugacy.phi h
  exact (by decide : (4 : ℤ) ≠ 0) (congrArg Multiplicative.toAdd z)

private abbrev pattern := pin⁻¹ * shift u pin

private theorem track_f : track r3 = L pattern := by
  calc
    _ = (L pin)⁻¹ * R ((q x)⁻¹ * (q y)^3 * q x) * L pin * (R u)⁻¹ := by
      simp only [r3,X,Y,track_x,track_y,u,map_mul,map_inv,map_pow,inv_pow,mul_inv_rev,mul_assoc]
    _ = (L pin)⁻¹ * (R u * L pin * R u⁻¹) := by rw [rel]; simp only [map_inv,mul_assoc]
    _ = L pattern := by rw [← SemidirectProduct.inl_aut,map_mul,map_inv]

private theorem track_conjugate (g : F) :
    track (g*r3*g⁻¹) = L (shift (q g) pattern) := by
  rw [map_mul,map_mul,map_inv,track_f,← position]
  generalize track g = a
  calc
    a * L pattern * a⁻¹ =
        L a.left * (R a.right * L pattern * R a.right⁻¹) * (L a.left)⁻¹ := by
      have splitEq : a = L a.left * R a.right := (SemidirectProduct.inl_left_mul_inr_right a).symm
      conv_lhs => rw [splitEq]
      simp only [map_inv,mul_inv_rev,mul_assoc]
    _ = L (shift a.right pattern) := by
      rw [← SemidirectProduct.inl_aut,← map_inv,← map_mul,← map_mul]
      congr 1
      exact mul_inv_cancel_comm ..

private theorem pattern_at (g z : B) :
    ((shift g pattern) z).toAdd = (if z = g*u then 1 else 0) - (if z = g then 1 else 0) := by
  classical
  change -((pin (g⁻¹*z)).toAdd) + (pin (u⁻¹*(g⁻¹*z))).toAdd = _
  change -(if g⁻¹*z = 1 then 1 else 0) + (if u⁻¹*(g⁻¹*z) = 1 then 1 else 0) = _
  simp only [inv_mul_eq_one,eq_comm (a := g) (b := z),
    eq_comm (a := u) (b := g⁻¹*z)]
  have h : g⁻¹*z = u ↔ z = g*u := inv_mul_eq_iff_eq_mul
  simp only [h]
  ring

/-- 語をたどったときに商群の各位置に残る整数。 -/
def marker (w : F) (z : B) : ℤ := ((track w).left z).toAdd

theorem marker_conjugate (g : F) (z : B) :
    marker (g*r3*g⁻¹) z =
      (if z = q g * (q y)^4 then 1 else 0) - (if z = q g then 1 else 0) := by
  unfold marker
  rw [track_conjugate]
  exact pattern_at (q g) z

private theorem same_pattern {g h : B} (eq : shift g pattern = shift h pattern) : g = h := by
  classical
  by_contra ne
  have here : g ≠ g*u := fun same => u_ne_one (by simpa using (congrArg (fun z => g⁻¹*z) same.symm))
  have ev := congrArg (fun t : Values => (t g).toAdd) eq
  change ((shift g pattern) g).toAdd = ((shift h pattern) g).toAdd at ev
  rw [pattern_at,pattern_at] at ev
  simp [here,ne] at ev
  split at ev <;> omega

/-- 二つの共役が K/[K,K] で一致する必要十分条件。 -/
theorem conjugate_eq_iff (g h : F) :
    π (g*r3*g⁻¹) = π (h*r3*h⁻¹) ↔ q g = q h := by
  constructor
  · intro eq
    have eq' := congrArg (QuotientGroup.lift D track kills_derived) eq
    change track (g*r3*g⁻¹) = track (h*r3*h⁻¹) at eq'
    rw [track_conjugate,track_conjugate] at eq'
    exact same_pattern (SemidirectProduct.inl_injective eq')
  · intro eq
    have mem : h⁻¹*g ∈ K := (QuotientGroup.eq_one_iff _).mp
      (show q (h⁻¹*g) = 1 by rw [map_mul,map_inv,eq,inv_mul_cancel])
    have comm : Commute (π (h⁻¹*g)) (π r3) := by
      apply commutatorElement_eq_one_iff_commute.mp
      rw [← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator mem
        (Subgroup.subset_normalClosure (Set.mem_singleton r3)))
    have e := congrArg (fun z => π h * z * (π g)⁻¹) comm.eq
    simpa [map_mul,map_inv,mul_assoc] using e

/-- E₃ の第二語は自由群で x (g f g⁻¹) y と書ける。g = xy⁻⁴。 -/
theorem endpoint_word :
    let g := x * (y^4)⁻¹
    pivot 4 = x * (g*r3*g⁻¹) * y := by decide +kernel

/-- 同じ分解を F/[K,K] で与える共役語をすべて特徴づける。 -/
theorem endpoint_label_iff (g : F) :
    π (pivot 4) = π (x * (g*r3*g⁻¹) * y) ↔ q g = q x * ((q y)^4)⁻¹ := by
  have cancel (a b : F) : π (x*a*y) = π (x*b*y) ↔ π a = π b := by
    simp only [map_mul,mul_left_inj,mul_right_inj]
  rw [endpoint_word,cancel,conjugate_eq_iff]
  simp only [map_mul,map_inv,map_pow]
  exact eq_comm

/-- S の第二語では、外側を x と y に固定した同じ分解は F/K でもできない。 -/
theorem start_excludes_label (g : F) : q (pivot 5) ≠ q (x * (g*r3*g⁻¹) * y) := by
  intro eq
  have kill : q r3 = 1 := quotientMap_relator r3
  have start : pivot 5 = b5 := by decide +kernel
  have xy : x*y = ak (-1) := by decide +kernel
  have same : q b5 = q (ak (-1)) := by
    rw [← start,← xy,eq]
    simp [kill]
  exact Candidate.AK3Nonconjugacy.quotient_not_signedConj (-1) ⟨1,Or.inl (by simpa using same.symm)⟩

end

end AK3.E3ReturnQuestion.ConjugatorLabels
