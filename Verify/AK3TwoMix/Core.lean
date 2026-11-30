import Verify.AK3TwoMix.Semantics

namespace Candidate.AK3TwoMix
open Verify.AtomicSemantics Candidate.AK3AtomicInvariants
universe u
variable {H : Type u} [Group H]

theorem signed_symm {s t : H} (h : SignedConj s t) : SignedConj t s := by
  rcases h with ⟨c,h | h⟩
  · refine ⟨c⁻¹, Or.inl ?_⟩; rw [h]; group
  · refine ⟨c⁻¹, Or.inr ?_⟩; rw [h]; group

theorem signed_trans {r s t : H} (hrs : SignedConj r s) (hst : SignedConj s t) :
    SignedConj r t := by
  rcases hst with ⟨c,h | h⟩
  · rw [h]; exact signed_conj hrs c
  · rw [h]; exact signed_conj (signed_inv hrs) c

theorem signed_one_iff (s : H) : SignedConj s 1 ↔ s=1 := by
  constructor
  · rintro ⟨c,h | h⟩
    · have he := congrArg (fun z : H => c⁻¹*z*c) h
      simpa [mul_assoc] using he.symm
    · have he := congrArg (fun z : H => c⁻¹*z*c) h
      have hi : s⁻¹=1 := by simpa [mul_assoc] using he.symm
      simpa using congrArg Inv.inv hi
  · rintro rfl; exact signed_refl 1

theorem one_signed_iff (s : H) : SignedConj 1 s ↔ s=1 := by
  constructor
  · intro h; exact (signed_one_iff s).mp (signed_symm h)
  · rintro rfl; exact signed_refl 1

theorem step_first_signed (a b : H) (m : Move) (r s : H)
    (hm : m≠.m2 ∧ m≠.m3) : SignedConj r (stepH a b m (r,s)).1 := by
  cases m with
  | m2 => exact (hm.1 rfl).elim
  | m3 => exact (hm.2 rfl).elim
  | m0 => exact signed_inv (signed_refl r)
  | m6 => exact signed_conj (signed_refl r) a
  | m7 => simpa [stepH] using signed_conj (signed_refl r) a⁻¹
  | m8 => exact signed_conj (signed_refl r) b
  | m9 => simpa [stepH] using signed_conj (signed_refl r) b⁻¹
  | _ => exact signed_refl r

theorem step_from_one (a b B s : H) (m : Move)
    (hm : m≠.m2 ∧ m≠.m3) (hs : SignedConj B s) :
    (stepH a b m (1,s)).1=1 ∧ SignedConj B (stepH a b m (1,s)).2 := by
  cases m with
  | m2 => exact (hm.1 rfl).elim
  | m3 => exact (hm.2 rfl).elim
  | m1 => exact ⟨rfl, signed_inv hs⟩
  | m10 => exact ⟨rfl, signed_conj hs a⟩
  | m11 => exact ⟨rfl, by simpa [stepH] using signed_conj hs a⁻¹⟩
  | m12 => exact ⟨rfl, signed_conj hs b⟩
  | m13 => exact ⟨rfl, by simpa [stepH] using signed_conj hs b⁻¹⟩
  | _ => simpa [stepH] using And.intro (rfl : (1:H)=1) hs

theorem no_mix_first_signed (a b : H) (ms : List Move) (r s : H)
    (hm : NoFirstMix ms) : SignedConj r (runH a b ms (r,s)).1 := by
  induction ms generalizing r s with
  | nil => exact signed_refl r
  | cons m ms ih =>
    have ht := step_first_signed a b m r s (hm m (by simp))
    exact signed_trans ht (ih (stepH a b m (r,s)).1 (stepH a b m (r,s)).2
      (fun n hn => hm n (by simp [hn])))

theorem no_mix_one (a b B s : H) (ms : List Move) (hm : NoFirstMix ms)
    (hs : SignedConj B s) :
    (runH a b ms (1,s)).1=1 ∧ SignedConj B (runH a b ms (1,s)).2 := by
  induction ms generalizing s with
  | nil => exact ⟨rfl,hs⟩
  | cons m ms ih =>
    have ht := step_from_one a b B s m (hm m (by simp)) hs
    have hi := ih (stepH a b m (1,s)).2 (fun n hn => hm n (by simp [hn])) ht.2
    have hsEq : stepH a b m (1,s) = (1,(stepH a b m (1,s)).2) := Prod.ext ht.1 rfl
    rw [← hsEq] at hi
    simpa only [runH] using hi

/-- The phase invariant makes no assertion on the middle second coordinate. -/
def PhaseInv (B : H) : ℕ → H × H → Prop
  | 0,s => s.1=1 ∧ SignedConj B s.2
  | 1,s => SignedConj B s.1
  | 2,s => s.1=1 → SignedConj B s.2
  | _+3,_ => True

theorem phase_nonmix (a b B : H) (n : ℕ) (r s : H) (m : Move)
    (hm : m≠.m2 ∧ m≠.m3) (hi : PhaseInv B n (r,s)) :
    PhaseInv B n (stepH a b m (r,s)) := by
  cases n with
  | zero =>
    rcases hi with ⟨hr,hs⟩
    change r=1 at hr
    subst r
    exact step_from_one a b B s m hm hs
  | succ n =>
    cases n with
    | zero => exact signed_trans hi (step_first_signed a b m r s hm)
    | succ n =>
      cases n with
      | zero =>
        intro he
        have hr : r=1 := (signed_one_iff r).mp (by
          simpa only [he] using step_first_signed a b m r s hm)
        subst r
        exact (step_from_one a b B s m hm (hi rfl)).2
      | succ n => trivial

theorem phase_mix (a b B : H) (n : ℕ) (r s : H) (m : Move)
    (hm : m=.m2 ∨ m=.m3) (hi : PhaseInv B n (r,s)) :
    PhaseInv B (n+1) (stepH a b m (r,s)) := by
  cases n with
  | zero =>
    rcases hi with ⟨hr,hs⟩
    change r=1 at hr
    subst r
    rcases hm with rfl | rfl
    · simpa [PhaseInv,stepH] using hs
    · simpa [PhaseInv,stepH] using signed_inv hs
  | succ n =>
    cases n with
    | zero =>
      rcases hm with rfl | rfl
      · intro he
        have hs : s=r⁻¹ := by
          have h := congrArg (fun z : H => r⁻¹*z) he
          simpa [stepH,mul_assoc] using h
        simpa [stepH,hs] using signed_inv hi
      · intro he
        have hs : s=r := by
          have h := congrArg (fun z : H => r⁻¹*z) he
          have ht : s⁻¹=r⁻¹ := by simpa [stepH,mul_assoc] using h
          simpa using congrArg Inv.inv ht
        simpa [PhaseInv,stepH,hs] using hi
    | succ n => cases n <;> trivial

theorem phase_step (a b B : H) (n : ℕ) (s : H × H) (m : Move)
    (hi : PhaseInv B n s) :
    PhaseInv B (n+(if IsFirstMix m then 1 else 0)) (stepH a b m s) := by
  rcases s with ⟨r,s⟩
  by_cases hm : m=.m2 ∨ m=.m3
  · have h := phase_mix a b B n r s m hm hi
    rcases hm with rfl | rfl <;> simpa [IsFirstMix] using h
  · have h := phase_nonmix a b B n r s m (by tauto) hi
    cases m <;> simp_all [IsFirstMix]

theorem phase_run (a b B : H) (ms : List Move) (n : ℕ) (s : H × H)
    (hi : PhaseInv B n s) : PhaseInv B (n+FirstMixCount ms) (runH a b ms s) := by
  induction ms generalizing n s with
  | nil => simpa [runH,FirstMixCount] using hi
  | cons m ms ih =>
    simpa only [FirstMixCount,runH,Nat.add_assoc] using
      ih (n+(if IsFirstMix m then 1 else 0)) (stepH a b m s) (phase_step a b B n s m hi)

theorem return_signedConj_of_mix_count_le_two (a b B T : H) (ms : List Move)
    (hc : FirstMixCount ms ≤ 2) (he : runH a b ms (1,B)=(1,T)) : SignedConj B T := by
  have hi := phase_run a b B ms 0 (1,B) (And.intro rfl (signed_refl B))
  simp only [Nat.zero_add,he] at hi
  by_cases h0 : FirstMixCount ms=0
  · have hh : (1:H)=1 ∧ SignedConj B T := by simpa [h0,PhaseInv] using hi
    exact hh.2
  · by_cases h1 : FirstMixCount ms=1
    · have hb : B=1 := (signed_one_iff B).mp (by simpa [h1,PhaseInv] using hi)
      have ht : T=1 := by
        have hh : runH a b ms (1,B)=(1,1) := by simpa [hb] using runH_one a b ms
        rw [he] at hh
        exact congrArg Prod.snd hh
      simp [hb,ht,signed_refl]
    · have h2 : FirstMixCount ms=2 := by omega
      have hh : (1:H)=1 → SignedConj B T := by simpa [h2,PhaseInv] using hi
      exact hh rfl

end Candidate.AK3TwoMix
