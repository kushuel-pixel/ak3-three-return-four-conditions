import PivotLifts

/-! K は f の正規閉包。K を可換化した商で二成分の残差を同時に消す。 -/
namespace AK3.E3ReturnQuestion.AbelianKernelLifts

open Verify AtomicSemantics Candidate.AK3AtomicInvariants
open MiddleQuotients UnrestrictedPaths SurvivingPivots PivotLifts
open scoped commutatorElement

abbrev K := RelatorClosure r3
abbrev D := ⁅K,K⁆
abbrev π := QuotientGroup.mk' D

theorem pivot_join_kernel {b : F} (gen : NormalWord (q b) = ⊤) :
    RelatorClosure b ⊔ K = ⊤ := by
  have im : (RelatorClosure b).map q = ⊤ := by
    exact (Subgroup.map_normalClosure ({b} : Set F) q (QuotientGroup.mk'_surjective _)).trans
      (by simpa only [Set.image_singleton] using gen)
  have h := Subgroup.comap_map_eq q (RelatorClosure b)
  rw [im,Subgroup.comap_top] at h
  simpa only [q,quotientMap,QuotientGroup.ker_mk'] using h.symm

/-- b の像が F/K を正規生成すれば、[K,F] は b の正規閉包と [K,K] で覆える。 -/
theorem correction_subgroup {b : F} (gen : NormalWord (q b) = ⊤) :
    PivotLifts.residual ≤ RelatorClosure b ⊔ D := by
  change ⁅K,(⊤ : Subgroup F)⁆ ≤ _
  rw [Subgroup.commutator_comm,← pivot_join_kernel gen,Subgroup.commutator_sup_right]
  exact sup_le_sup (Subgroup.commutator_le_left ..) le_rfl

private theorem correct {T : Subgroup F} [T.Normal] {b a target : F}
    (mem : a / target ∈ RelatorClosure b ⊔ T) :
    ∃ a' : F, Modulo b a a' ∧ a' / target ∈ T := by
  obtain ⟨n,hn,r,hr,eq⟩ := Subgroup.mem_sup_of_normal_right.mp mem
  refine ⟨n⁻¹*a,?_,?_⟩
  · have killed : quotientMap b n = 1 := (QuotientGroup.eq_one_iff _).mpr hn
    simp [Modulo,killed,signed_refl]
  · have same : n⁻¹*a / target = r := by
      rw [div_eq_mul_inv,mul_assoc,← div_eq_mul_inv,← eq,inv_mul_cancel_left]
    rwa [same]

/-- d を使って第一語を T まで補正できれば、次にその第一語で第二語も補正できる。 -/
theorem correct_pair_mod {T : Subgroup F} [T.Normal] {p d e : F}
    (hp : p/r3 ∈ RelatorClosure d ⊔ T) (hd : d/e ∈ K) :
    ∃ p' d' : F, Chain (p,d) (p',d') ∧ p'/r3 ∈ T ∧ d'/e ∈ T := by
  obtain ⟨p',step₁,first⟩ := correct hp
  have covers : K ≤ RelatorClosure p' ⊔ T := by
    apply Subgroup.normalClosure_le_normal
    intro w hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    have h₁ : p' / r3 ∈ RelatorClosure p' ⊔ T := (le_sup_right : T ≤ RelatorClosure p' ⊔ T) first
    have h₂ : p' ∈ RelatorClosure p' ⊔ T :=
      (le_sup_left : RelatorClosure p' ≤ RelatorClosure p' ⊔ T) (Subgroup.subset_normalClosure (Set.mem_singleton _))
    simpa [div_eq_mul_inv,mul_assoc] using (RelatorClosure p' ⊔ T).mul_mem
      ((RelatorClosure p' ⊔ T).inv_mem h₁) h₂
  obtain ⟨d',step₂,second⟩ := correct (covers hd)
  exact ⟨p',d',(Relation.ReflTransGen.single (.next step₁ : Link (p,d) (d,p'))).tail (.next step₂),
    first,second⟩

/-- 前回の [K,F] 内の二つの誤差を、相手の語を順に固定して [K,K] 内に移す。 -/
theorem correct_both (p d e : F) (gen : NormalWord (q e) = ⊤)
    (hp : p/r3 ∈ PivotLifts.residual) (hd : d/e ∈ PivotLifts.residual) :
    ∃ p' d' : F, Chain (p,d) (p',d') ∧ p'/r3 ∈ D ∧ d'/e ∈ D := by
  have inside : PivotLifts.residual ≤ K := Subgroup.commutator_le_left ..
  have ed : q d = q e := QuotientGroup.eq_iff_div_mem.mpr (inside hd)
  exact correct_pair_mod ((correction_subgroup (ed ▸ gen)) hp) (inside hd)

/-- 同一の実操作列で、E₃ との差を二語とも [K,K] に入れられる。 -/
theorem endpoint_derived : ∃ ms : List Move,
    let t := evalState (wordRun ms S)
    t.1 / (evalState E3).1 ∈ D ∧ t.2 / (evalState E3).2 ∈ D := by
  have target : evalState E3 = (r3,pivot 4) := by decide +kernel
  obtain ⟨pre,hp,hd⟩ := endpoint_residual
  rw [target] at hp hd
  obtain ⟨p',d',cor,l,r⟩ := correct_both _ _ _ (pivot_generates 4) hp hd
  have start : Chain (evalState S) (evalState (wordRun pre S)) :=
    (group_iff_chain ..).mp ⟨pre,(eval_wordRun ..).symm⟩
  obtain ⟨ms,eq⟩ := (group_iff_chain ..).mpr (start.trans cor)
  exact ⟨ms,by simpa only [eval_wordRun,eq,target] using And.intro l r⟩

end AK3.E3ReturnQuestion.AbelianKernelLifts
