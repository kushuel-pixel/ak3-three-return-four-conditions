import ThreeGapTwelve

/-! 長さ13の中央候補と、必要な第二語を両側で個別に排除する有限置換表現。 -/
namespace AK3.E3ReturnQuestion.ThreeGapThirteen

open Verify AtomicSemantics Candidate.AK3AtomicInvariants Candidate.AK3TwoMix
open Cyclic13 ThreeFirstMix TwoSidedD MiddleQuotients PowerFamilies ThreeGaps ThreeGapOdd

set_option maxRecDepth 12000

abbrev Parameters := ℤ × ℤ × ℤ × ℤ

/-- 順に (k,a,b,c)。 -/
def finalists : Fin 4 → Parameters :=
  ![(5,-4,-3,3), (5,-4,3,-3), (9,0,1,-9), (-3,0,7,-3)]

private def modSix (t : Parameters) : Bool :=
  let (_,a,b,c) := t
  decide (a%2 = 0 ∧ b%6 = a%6+1 ∧ c%6 = 3)

private def passesProfile (t : Parameters) : Bool :=
  let (k,a,b,c) := t
  @decide (OddProfile k a b c) (by unfold OddProfile; infer_instance)

theorem counts : (ThreeGapEven.gapCandidates 10).length = 256 ∧
    (ThreeGapEven.gapCandidates 10).countP modSix = 28 ∧
    (((ThreeGapEven.gapCandidates 10).filter modSix).filter passesProfile) = List.ofFn finalists := by
  decide +kernel

private theorem enumerated {k a b c : ℤ} (len : |a|+|b|+|c| = 10)
    (hb : b ≠ 0) (hc : c ≠ 0) (pinch : 4 ∣ b ∨ 3 ∣ c)
    (sign : k+a+b+c = 1 ∨ k+a+b+c = -1) :
    (k,a,b,c) ∈ ThreeGapEven.gapCandidates 10 := by
  have index (z : ℤ) (hz : |z| ≤ 10) :
      (z+10).toNat < 21 ∧ ((z+10).toNat : ℤ)-10 = z := by
    have := abs_le.mp hz
    omega
  have bounds : |a| ≤ 10 ∧ |b| ≤ 10 ∧ |c| ≤ 10 := by
    have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg c; omega
  obtain ⟨ia,ea⟩ := index a bounds.1
  obtain ⟨ib,eb⟩ := index b bounds.2.1
  obtain ⟨ic,ec⟩ := index c bounds.2.2
  simp [ThreeGapEven.gapCandidates,List.bind_eq_flatMap]
  refine ⟨_,ia,_,ib,_,ic,?_⟩
  rw [ea,eb,ec]
  simp [guard,hb,hc,pinch,len]
  omega

/-- 指数和・入口条件と既知の奇数枝の合同条件から、長さ13の候補を尽くす。 -/
theorem classify {k a b c : ℤ} (len : 3+|a|+|b|+|c| = 13) (hb : b ≠ 0) (hc : c ≠ 0)
    (pinch : 4 ∣ b ∨ 3 ∣ c) (cross : Modulo (b5*r3^k) r3 (gapWord a b c)) :
    ∃ i : Fin 4, finalists i = (k,a,b,c) := by
  have sign := forward_exponent_sum cross
  have parity (z : ℤ) : |z|%2 = z%2 := by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz]; omega
  have odd : k%2 = 1 := by
    have := parity a; have := parity b; have := parity c; omega
  apply List.mem_ofFn.mp
  rw [← counts.2.2,List.mem_filter,List.mem_filter]
  exact ⟨⟨enumerated (by omega) hb hc pinch sign,
    by simpa only [modSix,decide_eq_true_eq] using forward_odd_residues pinch cross odd⟩,
    by simpa only [passesProfile,decide_eq_true_eq] using odd_profile odd pinch cross⟩

def u (t : Parameters) := b5 * r3^t.1
def v (t : Parameters) := gapWord t.2.1 t.2.2.1 t.2.2.2
def required (t : Parameters) := (u t)⁻¹ * v t

private def ten := model
  ([1,2,3,4,5,6,7,8,9] : List (Fin 10)).formPerm
  (([0,1,2,7,4,3] : List (Fin 10)).formPerm * ([8,9] : List (Fin 10)).formPerm)

structure Test where
  degree : ℕ
  repr : F →* Equiv.Perm (Fin degree)
  fOrder : ℕ
  dOrder : ℕ

def leftTests : Fin 4 → Test :=
  let first : Test := ⟨10,ten,9,4⟩
  let last : Test := ⟨9,ThreeGapShort.nineOrderThree,3,7⟩
  ![first,first,last,last]

def rightTests : Fin 4 → Test :=
  let first : Test := ⟨7,model ([0,1,4,2,3,5,6] : List (Fin 7)).formPerm
    (([0,1] : List (Fin 7)).formPerm * ([2,3] : List (Fin 7)).formPerm *
      ([4,5,6] : List (Fin 7)).formPerm),5,7⟩
  ![first,first,
  ⟨7,model (([0,2,3] : List (Fin 7)).formPerm * ([1,4,6] : List (Fin 7)).formPerm)
    (([0,1] : List (Fin 7)).formPerm * ([2,3,4,5,6] : List (Fin 7)).formPerm),12,10⟩,
  ⟨5,model ([2,4,3] : List (Fin 5)).formPerm ([0,1,2,3,4] : List (Fin 5)).formPerm,2,5⟩]

private abbrev ExactOrder {G : Type*} [Group G] (g : G) (n : ℕ) :=
  0 < n ∧ g^n = 1 ∧ ∀ j : Fin n, 0 < j.val → g^j.val ≠ 1

private theorem order_eq {G : Type*} [Group G] {g : G} {n : ℕ} (h : ExactOrder g n) :
    orderOf g = n :=
  (orderOf_eq_iff h.1).mpr ⟨h.2.1,fun j hj => h.2.2 ⟨j,hj⟩⟩

def Test.Rejects (w : Test) (rel d : F) : Prop :=
  w.repr rel = 1 ∧ orderOf (w.repr r3) = w.fOrder ∧ orderOf (w.repr d) = w.dOrder ∧
    w.fOrder ≠ w.dOrder

private theorem check (w : Test) (rel d : F) (kill : w.repr rel = 1)
    (hf : ExactOrder (w.repr r3) w.fOrder) (hd : ExactOrder (w.repr d) w.dOrder)
    (ne : w.fOrder ≠ w.dOrder) : w.Rejects rel d := ⟨kill,order_eq hf,order_eq hd,ne⟩

theorem order_checks (i : Fin 4) :
    (leftTests i).Rejects (u (finalists i)) (required (finalists i)) ∧
    (rightTests i).Rejects (v (finalists i)) (required (finalists i)) := by
  fin_cases i <;> constructor <;> apply check <;> decide +kernel

theorem middle_steps (i : Fin 4) :
    let t := finalists i
    wordStep .m2 ((u t).toWord,(required t).toWord) = ((v t).toWord,(required t).toWord) ∧
      (required t).toWord.length = (![69,69,103,49] : Fin 4 → ℕ) i := by
  fin_cases i <;> decide +kernel

private theorem signed_order {G : Type*} [Group G] {g h : G} (hc : SignedConj g h) :
    orderOf h = orderOf g := by
  obtain ⟨a,eq | eq⟩ := hc
  · rw [eq]; exact (MulAut.conj a).orderOf_eq _
  · rw [eq,← orderOf_inv g]; exact (MulAut.conj a).orderOf_eq _

private theorem matching_order {u v : F} {d : Word} (w : Test)
    (m : Match u.toWord d v.toWord) :
    orderOf (w.repr (FreeGroup.mk d)) = orderOf (w.repr (u⁻¹*v)) := by
  rcases m with m | m
  all_goals
    have eq := congrArg Prod.fst (congrArg evalState m)
    rw [eval_wordStep] at eq
    simp only [groupStep,evalState,FreeGroup.mk_toWord] at eq
    rw [← eq,inv_mul_cancel_left]
  rw [map_inv,orderOf_inv]

private theorem reject_halves {u v : F} {l r : Test} {d : Word}
    (left : l.Rejects u (u⁻¹*v)) (right : r.Rejects v (u⁻¹*v)) (m : Match u.toWord d v.toWord) :
    ¬ Half S (u.toWord,d) ∧ ¬ Half (v.toWord,d) outer := by
  constructor
  · rintro ⟨ms,nmix,arr⟩
    have test := (one_mix_ends l.repr nmix arr).2
      (by simpa [project,evalState,FreeGroup.mk_toWord] using left.1)
    have rf : FreeGroup.mk S.1 = r3 := by decide +kernel
    have eq := signed_order test
    simp only [project,evalState,rf] at eq
    exact left.2.2.2 (left.2.1.symm.trans (eq.trans ((matching_order _ m).trans left.2.2.1)))
  · rintro ⟨ms,nmix,arr⟩
    have test := (one_mix_ends r.repr nmix arr).1
      (by simpa [project,evalState,FreeGroup.mk_toWord] using right.1)
    have rf : FreeGroup.mk outer.1 = r3 := by decide +kernel
    have eq := signed_order test
    simp only [project,evalState,rf] at eq
    exact right.2.2.2 (right.2.1.symm.trans (eq.trans ((matching_order _ m).trans right.2.2.1)))

/-- 中央を渡れる任意の第二語について、始点からの前半も入口への後半も成立しない。 -/
theorem both_halves_blocked (i : Fin 4) (d : Word)
    (m : Match (u (finalists i)).toWord d (v (finalists i)).toWord) :
    ¬ Half S ((u (finalists i)).toWord,d) ∧ ¬ Half ((v (finalists i)).toWord,d) outer :=
  reject_halves (order_checks i).1 (order_checks i).2 m

/-- 両側の表現に共通する f と y の周期。 -/
def periods : Fin 4 → ℕ × ℕ := ![(45,6), (45,6), (12,10), (6,10)]

def sameResidues (t t₀ : Parameters) (nf ny : ℕ) : Prop :=
  t.1 % nf = t₀.1 % nf ∧ t.2.1 % ny = t₀.2.1 % ny ∧
  t.2.2.1 % ny = t₀.2.2.1 % ny ∧ t.2.2.2 % ny = t₀.2.2.2 % ny

private theorem same_images {t t₀ : Parameters} {nf ny : ℕ} (w : Test)
    (res : sameResidues t t₀ nf ny) (hf : w.repr r3 ^ nf = 1) (hy : w.repr y ^ ny = 1) :
    w.repr (u t) = w.repr (u t₀) ∧ w.repr (v t) = w.repr (v t₀) := by
  obtain ⟨hk,ha,hb,hc⟩ := res
  have eqpow {g : Equiv.Perm (Fin w.degree)} {n : ℕ} {j l : ℤ} (period : g ^ n = 1)
      (eq : j % n = l % n) : g^j = g^l :=
    (periodic period j).trans ((congrArg (fun z : ℤ => g^z) eq).trans (periodic period l).symm)
  simp only [u,v,gapWord,map_mul,map_inv,map_zpow]
  rw [eqpow hf hk,eqpow hy ha,eqpow hy hb,eqpow hy hc]
  exact ⟨rfl,rfl⟩

/-- 語長を固定せず、いずれかの行と指数の剰余が一致すれば同じ両側の障害が残る。 -/
theorem congruent_halves_blocked (i : Fin 4) (t : Parameters) (d : Word)
    (res : sameResidues t (finalists i) (periods i).1 (periods i).2)
    (m : Match (u t).toWord d (v t).toWord) :
    ¬ Half S ((u t).toWord,d) ∧ ¬ Half ((v t).toWord,d) outer := by
  have periods_ok : ∀ w ∈ [leftTests i,rightTests i],
      w.repr r3 ^ (periods i).1 = 1 ∧ w.repr y ^ (periods i).2 = 1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    fin_cases i <;> decide +kernel
  have same (w : Test) (hw : w ∈ [leftTests i,rightTests i]) :=
    same_images w res (periods_ok w hw).1 (periods_ok w hw).2
  obtain ⟨lu,lv⟩ := same _ (List.mem_cons_self ..)
  obtain ⟨ru,rv⟩ := same _ (show rightTests i ∈ [leftTests i,rightTests i] by simp)
  apply reject_halves (l := leftTests i) (r := rightTests i) (d := d) _ _ m
  · simpa only [Test.Rejects,required,map_mul,map_inv,lu,lv] using (order_checks i).1
  · simpa only [Test.Rejects,required,map_mul,map_inv,ru,rv] using (order_checks i).2

theorem min_length {k a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0)
    (h : Conditions (b5*r3^k) (gapWord a b c)) : 14 ≤ 3+|a|+|b|+|c| := by
  have old := ThreeGapTwelve.min_length hb hc h
  by_contra! short
  obtain ⟨pinch,cross,_⟩ := (conditions_iff k a b c).mp h
  obtain ⟨i,eq⟩ := classify (by omega) hb hc pinch cross
  have cond : Conditions (u (finalists i)) (v (finalists i)) := by rw [eq]; exact h
  obtain ⟨d,fit⟩ := (exists_fit_iff _ _ FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord).mpr
    (by simpa only [FreeGroup.mk_toWord] using cond)
  exact (both_halves_blocked i d fit.2.1).1 fit.1

end AK3.E3ReturnQuestion.ThreeGapThirteen
