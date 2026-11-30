import Verify.AtomicSemantics
import Verify.QGroup

/-! Author candidate for ACC_AK3_ATOMIC_INVARIANTS_LEAN_001.
Only zero-mix image invariance and the one-mix exponent obstruction.
No HNN nonconjugacy premise or conclusion is introduced. -/
namespace Candidate.AK3AtomicInvariants

open Verify Verify.AtomicSemantics

def IsFirstMix : Move → Bool
  | .m2 | .m3 => true
  | _ => false

def FirstMixCount : List Move → ℕ
  | [] => 0
  | m :: ms => (if IsFirstMix m then 1 else 0) + FirstMixCount ms

def NoFirstMix (ms : List Move) : Prop :=
  ∀ m ∈ ms, m ≠ .m2 ∧ m ≠ .m3

@[simp] theorem count_nil : FirstMixCount [] = 0 := rfl

theorem count_append (xs ys : List Move) :
    FirstMixCount (xs ++ ys) = FirstMixCount xs + FirstMixCount ys := by
  induction xs with
  | nil => simp [FirstMixCount]
  | cons m ms ih => simp only [List.cons_append, FirstMixCount, ih, Nat.add_assoc]

theorem noFirstMix_iff_count_zero (ms : List Move) :
    NoFirstMix ms ↔ FirstMixCount ms = 0 := by
  induction ms with
  | nil => simp [NoFirstMix, FirstMixCount]
  | cons m ms ih =>
    cases m <;> simp_all [NoFirstMix, FirstMixCount, IsFirstMix]

def SignedConj {H : Type*} [Group H] (s t : H) : Prop :=
  ∃ c : H, t = c * s * c⁻¹ ∨ t = c * s⁻¹ * c⁻¹

theorem signed_refl {H : Type*} [Group H] (s : H) : SignedConj s s := by
  exact ⟨1, Or.inl (by simp)⟩

theorem signed_inv {H : Type*} [Group H] {s t : H}
    (h : SignedConj s t) : SignedConj s t⁻¹ := by
  rcases h with ⟨c, h | h⟩
  · refine ⟨c, Or.inr ?_⟩
    rw [h]
    group
  · refine ⟨c, Or.inl ?_⟩
    rw [h]
    group

theorem signed_conj {H : Type*} [Group H] {s t : H}
    (h : SignedConj s t) (d : H) : SignedConj s (d * t * d⁻¹) := by
  rcases h with ⟨c, h | h⟩
  · refine ⟨d * c, Or.inl ?_⟩
    rw [h]
    group
  · refine ⟨d * c, Or.inr ?_⟩
    rw [h]
    group

theorem image_step {H : Type*} [Group H] (f : F →* H)
    (m : Move) (r s : F) (b : H)
    (hm : m ≠ .m2 ∧ m ≠ .m3) (hr : f r = 1)
    (hs : SignedConj b (f s)) :
    f (groupStep m (r,s)).1 = 1 ∧
      SignedConj b (f (groupStep m (r,s)).2) := by
  cases m with
  | m2 => exact (hm.1 rfl).elim
  | m3 => exact (hm.2 rfl).elim
  | m0 => exact ⟨by simp [groupStep, hr], hs⟩
  | m1 => exact ⟨hr, by simpa [groupStep] using signed_inv hs⟩
  | m4 => exact ⟨hr, by simpa [groupStep, hr] using hs⟩
  | m5 => exact ⟨hr, by simpa [groupStep, hr] using hs⟩
  | m6 => exact ⟨by simp [groupStep, X, hr], hs⟩
  | m7 => exact ⟨by simp [groupStep, X, hr], hs⟩
  | m8 => exact ⟨by simp [groupStep, Y, hr], hs⟩
  | m9 => exact ⟨by simp [groupStep, Y, hr], hs⟩
  | m10 => exact ⟨hr, by simpa [groupStep, X] using signed_conj hs (f x)⟩
  | m11 => exact ⟨hr, by simpa [groupStep, X] using signed_conj hs (f X)⟩
  | m12 => exact ⟨hr, by simpa [groupStep, Y] using signed_conj hs (f y)⟩
  | m13 => exact ⟨hr, by simpa [groupStep, Y] using signed_conj hs (f Y)⟩

theorem image_run_invariant {H : Type*} [Group H] (f : F →* H)
    (ms : List Move) (r s : F) (b : H)
    (hm : NoFirstMix ms) (hr : f r = 1) (hs : SignedConj b (f s)) :
    f (groupRun ms (r,s)).1 = 1 ∧ SignedConj b (f (groupRun ms (r,s)).2) := by
  induction ms generalizing r s with
  | nil => exact ⟨hr, hs⟩
  | cons m ms ih =>
    have ht := image_step f m r s b (hm m (by simp)) hr hs
    exact ih (groupStep m (r,s)).1 (groupStep m (r,s)).2
      (fun n hn => hm n (by simp [hn])) ht.1 ht.2

/-- A1: arbitrary target group and homomorphism, with all twelve nonmix moves. -/
theorem image_run {H : Type*} [Group H] (f : F →* H)
    (ms : List Move) (r s : F) (hr : f r = 1) (hm : NoFirstMix ms) :
    f (groupRun ms (r,s)).1 = 1 ∧
      ∃ c : H, f (groupRun ms (r,s)).2 = c * f s * c⁻¹ ∨
        f (groupRun ms (r,s)).2 = c * (f s)⁻¹ * c⁻¹ :=
  image_run_invariant f ms r s (f s) hm hr (signed_refl (f s))

abbrev RelatorClosure (r : F) : Subgroup F := Subgroup.normalClosure ({r} : Set F)

abbrev RelatorQuotient (r : F) := F ⧸ RelatorClosure r

def quotientMap (r : F) : F →* RelatorQuotient r := QuotientGroup.mk' (RelatorClosure r)

theorem quotientMap_relator (r : F) : quotientMap r r = 1 := by
  apply (QuotientGroup.eq_one_iff r).mpr
  exact Subgroup.subset_normalClosure (Set.mem_singleton r)

/-- A2: the real quotient killing the first relator. -/
theorem quotient_run (ms : List Move) (r s : F) (hm : NoFirstMix ms) :
    quotientMap r (groupRun ms (r,s)).1 = 1 ∧
      SignedConj (quotientMap r s) (quotientMap r (groupRun ms (r,s)).2) :=
  image_run (quotientMap r) ms r s (quotientMap_relator r) hm

def r3 : F := X * y ^ 3 * x * Y ^ 4
def b5 : F := x ^ 2 * Y ^ 5 * X * y ^ 5
def ak (k : ℤ) : F := x * y ^ (-k)

theorem ak3_zero_mix_necessary (ms : List Move) (k : ℤ)
    (hm : NoFirstMix ms) (he : groupRun ms (r3,b5) = (r3,ak k)) :
    SignedConj (quotientMap r3 b5) (quotientMap r3 (ak k)) := by
  have h := (quotient_run ms r3 b5 hm).2
  simpa only [he] using h

def chi (w : F) : ℤ := (Verify.QModel.toQ w).a

@[simp] theorem chi_one : chi 1 = 0 := by simp [chi]
@[simp] theorem chi_mul (u v : F) : chi (u*v) = chi u + chi v := by simp [chi]
@[simp] theorem chi_inv (u : F) : chi u⁻¹ = -chi u := by simp [chi]
@[simp] theorem chi_conj (c u : F) : chi (c*u*c⁻¹) = chi u := by simp
@[simp] theorem chi_x : chi x = 1 := by simp [chi, Verify.QModel.qx]
@[simp] theorem chi_y : chi y = 0 := by simp [chi, Verify.QModel.qy]

@[simp] theorem chi_pow (u : F) (n : ℕ) : chi (u^n) = (n : ℤ) * chi u := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, Nat.cast_add, add_mul]

@[simp] theorem chi_r3 : chi r3 = 0 := by simp [r3, X, Y]
@[simp] theorem chi_b5 : chi b5 = 1 := by simp [b5, X, Y]

def UnitSign (z : ℤ) : Prop := z = 1 ∨ z = -1

theorem unitSign_neg {z : ℤ} (h : UnitSign z) : UnitSign (-z) := by
  rcases h with h | h <;> simp [UnitSign, h]

theorem chi_step (m : Move) (r s : F) :
    (chi (groupStep m (r,s)).1, chi (groupStep m (r,s)).2) =
      match m with
      | .m0 => (-chi r, chi s)
      | .m1 => (chi r, -chi s)
      | .m2 => (chi r + chi s, chi s)
      | .m3 => (chi r - chi s, chi s)
      | .m4 => (chi r, chi s + chi r)
      | .m5 => (chi r, chi s - chi r)
      | _ => (chi r, chi s) := by
  cases m <;> simp [groupStep, X, Y, sub_eq_add_neg]

theorem zero_step (m : Move) (r s : F) (hm : m ≠ .m2 ∧ m ≠ .m3)
    (hr : chi r = 0) (hs : UnitSign (chi s)) :
    chi (groupStep m (r,s)).1 = 0 ∧ UnitSign (chi (groupStep m (r,s)).2) := by
  have h := chi_step m r s
  cases m <;> simp_all [UnitSign]; omega

theorem unit_step (m : Move) (r s : F) (hm : m ≠ .m2 ∧ m ≠ .m3)
    (hr : UnitSign (chi r)) : UnitSign (chi (groupStep m (r,s)).1) := by
  have h := congrArg Prod.fst (chi_step m r s)
  cases m <;> simp_all [UnitSign]; omega

theorem unit_run (ms : List Move) (r s : F) (hm : NoFirstMix ms)
    (hr : UnitSign (chi r)) : UnitSign (chi (groupRun ms (r,s)).1) := by
  induction ms generalizing r s with
  | nil => exact hr
  | cons m ms ih =>
    exact ih (groupStep m (r,s)).1 (groupStep m (r,s)).2
      (fun n hn => hm n (by simp [hn])) (unit_step m r s (hm m (by simp)) hr)

/-- B1: the unique first-component mix may occur anywhere in a finite list. -/
theorem one_mix_unit (ms : List Move) (r s : F)
    (hr : chi r = 0) (hs : UnitSign (chi s)) (hc : FirstMixCount ms = 1) :
    UnitSign (chi (groupRun ms (r,s)).1) := by
  induction ms generalizing r s with
  | nil => simp [FirstMixCount] at hc
  | cons m ms ih =>
    by_cases hm : m = .m2 ∨ m = .m3
    · have hz : FirstMixCount ms = 0 := by
        rcases hm with rfl | rfl <;> simp_all [FirstMixCount, IsFirstMix]
      have hu : UnitSign (chi (groupStep m (r,s)).1) := by
        have h := congrArg Prod.fst (chi_step m r s)
        rcases hm with rfl | rfl <;> simp_all [UnitSign]; omega
      exact unit_run ms (groupStep m (r,s)).1 (groupStep m (r,s)).2
        ((noFirstMix_iff_count_zero ms).mpr hz) hu
    · have hnm : m ≠ .m2 ∧ m ≠ .m3 := by tauto
      have hcount : FirstMixCount ms = 1 := by
        cases m <;> simp_all [FirstMixCount, IsFirstMix]
      have ht := zero_step m r s hnm hr hs
      exact ih (groupStep m (r,s)).1 (groupStep m (r,s)).2 ht.1 ht.2 hcount

theorem one_mix_nonzero (ms : List Move) (r s : F)
    (hr : chi r = 0) (hs : chi s = 1 ∨ chi s = -1) (hc : FirstMixCount ms = 1) :
    chi (groupRun ms (r,s)).1 ≠ 0 := by
  have h := one_mix_unit ms r s hr hs hc
  rcases h with h | h <;> omega

theorem ak3_one_mix_nonzero (ms : List Move) (hc : FirstMixCount ms = 1) :
    chi (groupRun ms (r3,b5)).1 ≠ 0 :=
  one_mix_nonzero ms r3 b5 chi_r3 (Or.inl chi_b5) hc

theorem ak3_one_mix_not_signed_conj (ms : List Move) (c : F)
    (hc : FirstMixCount ms = 1) :
    (groupRun ms (r3,b5)).1 ≠ c * r3 * c⁻¹ ∧
    (groupRun ms (r3,b5)).1 ≠ c * r3⁻¹ * c⁻¹ := by
  have hn := ak3_one_mix_nonzero ms hc
  constructor <;> intro he <;> apply hn <;> rw [he] <;> simp

theorem ak3_one_mix_not_r3 (ms : List Move) (hc : FirstMixCount ms = 1) :
    (groupRun ms (r3,b5)).1 ≠ r3 := by
  intro he
  apply ak3_one_mix_nonzero ms hc
  rw [he, chi_r3]

/-- B2: all integer k, no constraint on the second endpoint is needed upstream. -/
theorem ak3_one_mix_not_endpoint (ms : List Move) (k : ℤ)
    (hc : FirstMixCount ms = 1) : groupRun ms (r3,b5) ≠ (r3,ak k) := by
  intro he
  have hn := ak3_one_mix_nonzero ms hc
  apply hn
  rw [he]
  exact chi_r3

end Candidate.AK3AtomicInvariants
