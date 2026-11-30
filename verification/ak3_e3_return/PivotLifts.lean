import SurvivingPivots

/-! f を消した像と指数和を同時に固定する持ち上げ。 -/
namespace AK3.E3ReturnQuestion.PivotLifts

open Verify AtomicSemantics Candidate.AK3AtomicInvariants Candidate.AK3TwoMix
open MiddleQuotients UnrestrictedPaths SurvivingPivots

private def coordinate (i : Fin 2) : F →* Multiplicative ℤ :=
  FreeGroup.lift fun g => Multiplicative.ofAdd (if g = i then 1 else 0)

def degree (i : Fin 2) (w : F) : ℤ := (coordinate i w).toAdd

@[simp] private theorem deg_mul (i : Fin 2) (a b : F) :
    degree i (a*b) = degree i a + degree i b := by simp [degree]
@[simp] private theorem deg_inv (i : Fin 2) (a : F) : degree i a⁻¹ = -degree i a := by simp [degree]
@[simp] private theorem deg_zpow (i : Fin 2) (a : F) (n : ℤ) :
    degree i (a^n) = n * degree i a := by simp [degree]

private theorem deg_pivot (j : ℤ) : degree 0 (pivot j) = 1 ∧ degree 1 (pivot j) = 0 := by
  simp [pivot,degree,coordinate,x,y]
private theorem deg_f : degree 0 r3 = 0 ∧ degree 1 r3 = -1 := by decide +kernel

private theorem same_x {a b : F} (eq : q a = q b) : degree 0 a = degree 0 b := by
  have ker : RelatorClosure r3 ≤ (coordinate 0).ker := by
    apply Subgroup.normalClosure_le_normal
    intro w hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    exact (show coordinate 0 r3 = 1 by decide +kernel)
  exact congrArg Multiplicative.toAdd (congrArg (QuotientGroup.lift _ (coordinate 0) ker) eq)

private def det (p : GroupState) :=
  degree 0 p.1 * degree 1 p.2 - degree 0 p.2 * degree 1 p.1

private theorem det_sq_step (m : Move) (p : GroupState) : (det (groupStep m p))^2 = (det p)^2 := by
  obtain ⟨a,b⟩ := p
  cases m <;> simp only [det,groupStep,X,Y,deg_mul,deg_inv] <;> ring

private theorem det_sq_chain {p t : GroupState} (path : Chain p t) : (det t)^2 = (det p)^2 := by
  obtain ⟨ms,rfl⟩ := (group_iff_chain p t).mpr path
  clear path
  induction ms generalizing p with
  | nil => rfl
  | cons m ms ih => exact (ih (p := groupStep m p)).trans (det_sq_step m p)

/-- 照合に b_j を使うと任意の商像を選べるが、f から渡る実際の次語の y 指数和は ±1。 -/
theorem first_lift_degree (j : ℤ) {v : F} (m : Modulo (pivot j) r3 v) :
    degree 1 v = -1 ∨ degree 1 v = 1 := by
  have kill : coordinate 1 (pivot j) = 1 := Multiplicative.toAdd.injective (deg_pivot j).2
  have rf : ((coordinate 1) r3).toAdd = -1 := deg_f.2
  obtain ⟨g,eq | eq⟩ := PrimitiveSlice.relator_image (coordinate 1) kill m
  · left; simpa [degree,rf] using congrArg Multiplicative.toAdd eq
  · right; simpa [degree,rf] using congrArg Multiplicative.toAdd eq

/-- q(b_k) は次語の像として実現できても、b_k 自身でこの一段を渡ることはできない。 -/
theorem no_direct_pivot (j k : ℤ) : ¬ Modulo (pivot j) r3 (pivot k) := by
  intro m
  have forced := first_lift_degree j m
  rw [(deg_pivot k).2] at forced
  omega

/-- j から k に進む実操作列で、両成分の B での像と y 指数和を同時に終点に合わせる。 -/
theorem matched_lift (j k : ℤ) : ∃ t : GroupState, Chain (r3,pivot j) t ∧
    q t.1 = 1 ∧ q t.2 = q (pivot k) ∧ degree 1 t.1 = -1 ∧ degree 1 t.2 = 0 := by
  obtain ⟨v,step₁,hv⟩ := any_next (pivot_generates j) r3 (q (pivot k))
  obtain ⟨g,step₂,hg⟩ := any_next (b := v) (hv ▸ pivot_generates k) (pivot j) 1
  have path : Chain (r3,pivot j) (g,v) :=
    ((Relation.ReflTransGen.single (.next step₁ : Link (r3,pivot j) (pivot j,v))).tail
      (.next step₂)).tail (.next (signed_refl _))
  have xg : degree 0 g = 0 := (same_x (hg.trans (quotientMap_relator r3).symm)).trans deg_f.1
  have xv := (same_x hv).trans (deg_pivot k).1
  have sq := det_sq_chain path
  simp only [det,xg,xv,deg_f.1,deg_f.2,(deg_pivot j).1,zero_mul,one_mul,zero_sub,neg_sq] at sq
  have unit : degree 1 g = 1 ∨ degree 1 g = -1 := sq_eq_one_iff.mp (by simpa using sq)
  have choose : ∃ p : F, Chain (r3,pivot j) (p,v) ∧ q p = 1 ∧ degree 1 p = -1 := by
    rcases unit with plus | minus
    · refine ⟨g⁻¹,path.trans ((group_iff_chain ..).mp ⟨[.m0],rfl⟩),?_,?_⟩
      · rw [map_inv,hg,inv_one]
      · rw [deg_inv,plus]
    · exact ⟨g,path,hg,minus⟩
  obtain ⟨p,pre,hp,yp⟩ := choose
  let d := v * p^(degree 1 v)
  have matchAtP : Modulo p v d := by simp [Modulo,d,quotientMap_relator,signed_refl]
  obtain ⟨suffix,_,endEq⟩ := (zero_mix_iff ..).mpr matchAtP
  refine ⟨(p,d),pre.trans ((group_iff_chain ..).mp ⟨suffix,endEq⟩),hp,?_,yp,?_⟩
  · simp [d,hp,hv]
  · simp [d,yp]

def observation (p : GroupState) := (q p.1,q p.2,degree 1 p.1,degree 1 p.2)

/-- S からの実際の14操作系の有限列で、商像と指数和を E₃ と一致させる。 -/
theorem endpoint_observation : ∃ ms : List Move,
    observation (evalState (wordRun ms S)) = observation (evalState E3) := by
  have start : evalState S = (r3,pivot 5) := by decide +kernel
  have finish : evalState E3 = (r3,pivot 4) := by decide +kernel
  obtain ⟨t,path,first,second,yp,yd⟩ := matched_lift 5 4
  obtain ⟨ms,run⟩ := (group_iff_chain ..).mpr path
  refine ⟨ms,?_⟩
  rw [eval_wordRun,start,run,finish]
  simp [observation,first,second,yp,yd,quotientMap_relator,deg_f,(deg_pivot 4).2]

/-- 観測値だけに依存し全操作に閉じる述語は、両端を分離できない。 -/
theorem no_observation_separator (P : B × B × ℤ × ℤ → Prop)
    (closed : Closed (fun t => P (observation t))) (start : P (observation (evalState S))) :
    P (observation (evalState E3)) := by
  obtain ⟨ms,matchEq⟩ := endpoint_observation
  rw [← matchEq,eval_wordRun]
  exact closed.preserves ((group_iff_chain ..).mp ⟨ms,rfl⟩) start

/-- f の像が中心的なら、q の値と y 指数和が一致する二語の像も一致する。 -/
theorem central_image_eq {G : Type*} [Group G] (h : F →* G)
    (central : ∀ w, Commute (h r3) (h w)) {a b : F} (eqB : q a = q b)
    (eqY : degree 1 a = degree 1 b) : h a = h b := by
  let adjust : F →* G :=
    { toFun := fun w => h w * (h r3)^(degree 1 w)
      map_one' := by simp [degree]
      map_mul' := by
        intro v w
        have swap := ((central w).zpow_left (degree 1 v)).eq
        rw [map_mul,deg_mul,zpow_add]
        calc
          _ = h v * (h w * (h r3)^(degree 1 v)) * (h r3)^(degree 1 w) := by group
          _ = _ := by rw [← swap]; group }
  have kills : RelatorClosure r3 ≤ adjust.ker := by
    apply Subgroup.normalClosure_le_normal
    intro w hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    change h r3 * (h r3)^(degree 1 r3) = 1
    simp [deg_f]
  have eq := congrArg (QuotientGroup.lift _ adjust kills) eqB
  change h a * (h r3)^(degree 1 a) = h b * (h r3)^(degree 1 b) at eq
  rw [eqY] at eq
  exact mul_right_cancel eq

open scoped commutatorElement

/-- K は f の正規閉包。残差群 [K,F] は F の正規部分群。 -/
abbrev residual := ⁅RelatorClosure r3,(⊤ : Subgroup F)⁆

/-- 一つの実操作列で、E₃ との二つの残差をともに [K,F] に入れられる。 -/
theorem endpoint_residual : ∃ ms : List Move,
    let t := evalState (wordRun ms S)
    t.1 / (evalState E3).1 ∈ residual ∧ t.2 / (evalState E3).2 ∈ residual := by
  let h := QuotientGroup.mk' residual
  have central (w : F) : Commute (h r3) (h w) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator
      (Subgroup.subset_normalClosure (Set.mem_singleton r3)) (Subgroup.mem_top w))
  obtain ⟨ms,eq⟩ := endpoint_observation
  simp only [observation,Prod.mk.injEq] at eq
  refine ⟨ms,?_⟩
  exact ⟨QuotientGroup.eq_iff_div_mem.mp (central_image_eq h central eq.1 eq.2.2.1),
    QuotientGroup.eq_iff_div_mem.mp (central_image_eq h central eq.2.1 eq.2.2.2)⟩

end AK3.E3ReturnQuestion.PivotLifts
