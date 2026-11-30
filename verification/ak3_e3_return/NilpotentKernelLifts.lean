import AbelianKernelLifts
import Mathlib.GroupTheory.Nilpotent

/-! K の下部中心列の任意の有限段で、S からの一つの操作列の両成分を E₃ に合わせる。 -/
namespace AK3.E3ReturnQuestion.NilpotentKernelLifts

open Verify AtomicSemantics Candidate.AK3AtomicInvariants
open SurvivingPivots AbelianKernelLifts UnrestrictedPaths
open scoped commutatorElement

/-- 一元で正規生成される冪零群は巡回群。中心による商について帰納する。 -/
private theorem cyclic_of_normal_generator (G : Type*) [Group G] [Group.IsNilpotent G] :
    ∀ a : G, NormalWord a = ⊤ → IsCyclic G := by
  refine Group.nilpotent_center_quotient_ind (P := fun H _ _ =>
    ∀ a : H, NormalWord a = ⊤ → IsCyclic H) G ?_ ?_
  · intro H _ _ _ _
    infer_instance
  · intro H _ _ ih a gen
    let z := QuotientGroup.mk' (Subgroup.center H)
    have mapped := Subgroup.map_normalClosure ({a} : Set H) z (QuotientGroup.mk'_surjective _)
    change (NormalWord a).map z = _ at mapped
    rw [gen,Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _),
      Set.image_singleton] at mapped
    have : IsCyclic (H ⧸ Subgroup.center H) := ih (z a) mapped.symm
    let := commGroupOfCyclicCenterQuotient z (by simp [z])
    apply isCyclic_iff_exists_zpowers_eq_top.mpr
    refine ⟨a,top_unique ?_⟩
    rw [← gen]
    exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (Subgroup.mem_zpowers a))

/-- d と K が F を正規生成するとき、d と任意の下部中心列の段を消した商は巡回群。 -/
theorem pivot_quotient_cyclic (n : ℕ) {d : F} (gen : NormalWord (q d) = ⊤) :
    IsCyclic (F ⧸ (RelatorClosure d ⊔ K.lowerCentralSeries n)) := by
  let N := RelatorClosure d ⊔ K.lowerCentralSeries n
  let h := QuotientGroup.mk' N
  have onto := QuotientGroup.mk'_surjective N
  have killed : (RelatorClosure d).map h = ⊥ := by
    rw [Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
    exact le_sup_left
  have full : K.map h = ⊤ := by
    have eq := congrArg (Subgroup.map h) (pivot_join_kernel gen)
    simpa only [Subgroup.map_sup,killed,bot_sup_eq,Subgroup.map_top_of_surjective h onto] using eq
  have : Group.IsNilpotent (F ⧸ N) := by
    apply Subgroup.nilpotent_iff_lowerCentralSeries.mpr
    refine ⟨n,?_⟩
    rw [← full,← Subgroup.map_lowerCentralSeries,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
    exact le_sup_right
  apply cyclic_of_normal_generator _ (h r3)
  have eq := Subgroup.map_normalClosure ({r3} : Set F) h onto
  simpa only [Set.image_singleton] using eq.symm.trans full

/-- 一つの深さを指定すると、同じ有限操作列で二語をともにその深さまで合わせられる。
mathlib の添字は 0 が K、1 が [K,K]、2 が [[K,K],K]。 -/
theorem endpoint_lower_central (n : ℕ) : ∃ ms : List Move,
    let t := evalState (wordRun ms S)
    t.1 / (evalState E3).1 ∈ K.lowerCentralSeries n ∧
      t.2 / (evalState E3).2 ∈ K.lowerCentralSeries n := by
  have target : evalState E3 = (r3,pivot 4) := by decide +kernel
  obtain ⟨pre,hp,hd⟩ := endpoint_derived
  rw [target] at hp hd
  let t := evalState (wordRun pre S)
  have inside : D ≤ K := Subgroup.commutator_le_left ..
  have agree : q t.2 = q (pivot 4) := QuotientGroup.eq_iff_div_mem.mpr (inside hd)
  let N := RelatorClosure t.2 ⊔ K.lowerCentralSeries n
  have : IsCyclic (F ⧸ N) := pivot_quotient_cyclic n (agree ▸ pivot_generates 4)
  have kill : D ≤ N := by
    rw [← QuotientGroup.ker_mk' N,← Subgroup.map_eq_bot_iff,Subgroup.map_commutator]
    exact Subgroup.commutator_self_eq_bot_iff.mpr inferInstance
  obtain ⟨p',d',chain,left,right⟩ := correct_pair_mod (kill hp) (inside hd)
  have start : Chain (evalState S) t :=
    (group_iff_chain ..).mp ⟨pre,(eval_wordRun ..).symm⟩
  obtain ⟨ms,eq⟩ := (group_iff_chain ..).mpr (start.trans chain)
  exact ⟨ms,by simpa only [eval_wordRun,eq,target] using And.intro left right⟩

end AK3.E3ReturnQuestion.NilpotentKernelLifts
