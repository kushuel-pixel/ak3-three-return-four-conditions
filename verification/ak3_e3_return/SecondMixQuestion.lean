import SecondMix

/-! 第二行への右乗算回数を指定した到達問題。中間語の長さと他の操作回数は自由。 -/
namespace AK3.E3ReturnQuestion.SecondMixQuestion

open Verify AtomicSemantics Candidate.AK3AtomicInvariants Candidate.AK3TwoMix
open ThreeFirstMix TwoSidedD MiddleQuotients SecondMix SurvivingPivots
open scoped commutatorElement

/-- 第二行への右乗算（m4 と m5）をちょうど k 回使う経路。 -/
def Exact (k : ℕ) (p q : WordState) : Prop :=
  ∃ ms, secondMixCount ms = k ∧ wordRun ms p = q

/-- l,a から b,r までの検査。n は両端 a,b の間に選ぶ語の数。
各語を消した商で、その左右の語が符号付き共役となることを要求する。 -/
def Tests : ℕ → F → F → F → F → Prop
  | 0, l, a, b, r => Modulo a l b ∧ Modulo b a r
  | n+1, l, a, b, r => ∃ c : F, Modulo a l c ∧ Tests n a c b r

private theorem change_left {n : ℕ} {l z a b r : F} (h : Modulo a l z)
    (tail : Tests n z a b r) : Tests n l a b r := by
  cases n with
  | zero => exact ⟨signed_trans h tail.1, tail.2⟩
  | succ n =>
    obtain ⟨c,hc,rest⟩ := tail
    exact ⟨c,signed_trans h hc,rest⟩

private theorem first_iff (n : ℕ) {p q : WordState} (hp : ReducedState p) (hq : ReducedState q) :
    (∃ ms, FirstMixCount ms = n+1 ∧ wordRun ms p = q) ↔
      Tests n (evalState p).2 (evalState p).1 (evalState q).1 (evalState q).2 := by
  induction n generalizing p q with
  | zero => exact one_mix_iff hp hq
  | succ n ih =>
    constructor
    · rintro ⟨ms,count,walk⟩
      obtain ⟨pre,m,post,rfl,zero,mix⟩ := split_at_mix ms 0 (by omega)
      let s := wordRun (pre ++ [m]) p
      have red : ReducedState s := wordRun_reduced _ _ hp
      have one : FirstMixCount (pre ++ [m]) = 1 := by
        rcases mix with rfl | rfl <;> simp [count_append,zero,FirstMixCount,IsFirstMix]
      have split : pre ++ m :: post = (pre ++ [m]) ++ post := by simp
      rw [split,count_append,one] at count
      rw [split,wordRun_append] at walk
      obtain ⟨left,bridge⟩ := (one_mix_iff hp red).mp ⟨_,one,rfl⟩
      have next := (ih red hq).mp ⟨post,by omega,walk⟩
      exact ⟨(evalState s).1,left,change_left bridge next⟩
    · rintro ⟨c,left,rest⟩
      let s : WordState := (c.toWord,p.1)
      have red : ReducedState s := ⟨FreeGroup.isReduced_toWord,hp.1⟩
      have hc : (evalState s).1 = c := FreeGroup.mk_toWord
      have first : Half p s := (one_mix_iff hp red).mpr (by
        rw [hc]
        exact ⟨left,signed_refl _⟩)
      obtain ⟨pre,one,hpre⟩ := first
      obtain ⟨post,count,hpost⟩ := (ih red hq).mpr (by rw [hc]; exact rest)
      exact ⟨pre ++ post,by rw [count_append,one,count]; omega,
        by rw [wordRun_append,hpre,hpost]⟩

private theorem swap_words (ms : List Move) (s : WordState) :
    wordRun (ms.map swapMove) s.swap = (wordRun ms s).swap := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    have step : wordStep (swapMove m) s.swap = (wordStep m s).swap := by
      obtain ⟨a,b⟩ := s
      cases m <;> rfl
    simpa only [List.map_cons,wordRun,step] using ih (wordStep m s)

private theorem swap_twice (ms : List Move) : (ms.map swapMove).map swapMove = ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => cases m <;> simp only [List.map_cons,ih] <;> rfl

/-- 任意の簡約済み両端で、ちょうど n+1 回の経路と n 個の中間語の検査は同値。 -/
theorem exact_iff_tests (n : ℕ) {p q : WordState} (hp : ReducedState p) (hq : ReducedState q) :
    Exact (n+1) p q ↔ Tests n (evalState p).1 (evalState p).2 (evalState q).2 (evalState q).1 := by
  have h := first_iff n (p := p.swap) (q := q.swap) ⟨hp.2,hp.1⟩ ⟨hq.2,hq.1⟩
  constructor
  · rintro ⟨ms,count,walk⟩
    exact h.mp ⟨ms.map swapMove,(swap_count ms).trans count,by rw [swap_words,walk]⟩
  · intro tests
    obtain ⟨ms,count,walk⟩ := h.mpr tests
    exact ⟨ms.map swapMove,by rw [← swap_count,swap_twice,count],
      (swap_words ms p.swap).trans (congrArg Prod.swap walk)⟩

/-- 高さ44の72組に適用する三回の問い。b₄ の両側で w と f を別々に照合する。 -/
theorem three_iff (w : Word) (red : FreeGroup.IsReduced w) :
    let b := FreeGroup.mk E3.2
    let f₀ := FreeGroup.mk f
    Exact 3 (w,E3.2) E3 ↔ ∃ u v : F,
      Modulo b (FreeGroup.mk w) u ∧ Modulo u b v ∧ Modulo v u b ∧ Modulo b v f₀ := by
  have target : ReducedState E3 := by
    constructor <;> apply FreeGroup.IsReduced.of_reduce_eq <;> decide +kernel
  rw [exact_iff_tests 2 (p := (w,E3.2)) (q := E3) ⟨red,target.2⟩ target]
  simp only [Tests,evalState,E3,exists_and_left]

/-- 高さ44の前回の例外族。33文字の自由簡約語で、商の像は f、自由群で符号付き非共役。 -/
def At44 (w : Word) : Prop :=
  FreeGroup.IsReduced w ∧ w.length = 33 ∧ FreeGroup.mk w / r3 ∈ AbelianKernelLifts.D ∧
    ¬ SignedConj (FreeGroup.mk w) r3

/-- k 回で帰還できる高さ44の例が一つでもあるか。 -/
def Question44 (k : ℕ) : Prop := ∃ w, At44 w ∧ Exact k (w,E3.2) E3

theorem question44_three_iff : Question44 3 ↔
    ∃ w u v, At44 w ∧ Modulo (FreeGroup.mk E3.2) (FreeGroup.mk w) u ∧
      Modulo u (FreeGroup.mk E3.2) v ∧ Modulo v u (FreeGroup.mk E3.2) ∧
      Modulo (FreeGroup.mk E3.2) v (FreeGroup.mk f) := by
  constructor
  · rintro ⟨w,hw,path⟩
    obtain ⟨u,v,h⟩ := (three_iff w hw.1).mp path
    exact ⟨w,u,v,hw,h⟩
  · rintro ⟨w,u,v,hw,h⟩
    exact ⟨w,hw,(three_iff w hw.1).mpr ⟨u,v,h⟩⟩

theorem exceptional_at44 : At44 FirstConjugacy.exceptional.toWord := by
  obtain ⟨size,member,separated⟩ := FirstConjugacy.exceptional_spec
  refine ⟨FreeGroup.isReduced_toWord,size,?_,?_⟩ <;> rwa [FreeGroup.mk_toWord]

private theorem xy_image_power (g : F) :
    ∃ n : ℤ, quotientMap (x*y) g = quotientMap (x*y) x ^ n := by
  let φ := quotientMap (x*y)
  have hy : φ y = (φ x)⁻¹ := (inv_eq_of_mul_eq_one_right
    (show φ x * φ y = 1 by rw [← map_mul]; exact quotientMap_relator _)).symm
  induction g using FreeGroup.induction_on with
  | one => exact ⟨0,by simp⟩
  | of i =>
    fin_cases i
    · exact ⟨1,(zpow_one _).symm⟩
    · exact ⟨-1,hy.trans (zpow_neg_one _).symm⟩
  | inv_of i ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨-n,by rw [map_inv,hn,zpow_neg]⟩
  | mul g h ig ih =>
    obtain ⟨m,hm⟩ := ig
    obtain ⟨n,hn⟩ := ih
    exact ⟨m+n,by rw [map_mul,hm,hn,zpow_add]⟩

private theorem xy_image {w : F} (same : w / r3 ∈ AbelianKernelLifts.D) :
    quotientMap (x*y) w = quotientMap (x*y) (pivot 4) := by
  let φ := quotientMap (x*y)
  have kill : AbelianKernelLifts.D ≤ φ.ker := Subgroup.commutator_le.mpr fun a _ b _ => by
    obtain ⟨m,hm⟩ := xy_image_power a
    obtain ⟨n,hn⟩ := xy_image_power b
    change φ ⁅a,b⁆ = 1
    rw [map_commutatorElement,show φ a = _ from hm,show φ b = _ from hn]
    exact (Commute.zpow_zpow_self _ _ _).commutator_eq
  have eq : φ w = φ r3 := div_eq_one.mp (by rw [← map_div]; exact kill same)
  have hy : φ y = (φ x)⁻¹ := (inv_eq_of_mul_eq_one_right
    (show φ x * φ y = 1 by rw [← map_mul]; exact quotientMap_relator _)).symm
  change φ w = φ (pivot 4)
  rw [eq]
  simp only [r3,pivot,X,Y,map_mul,map_pow,map_zpow,map_inv,hy]
  group

theorem xy_at_pivot : Modulo (pivot 4) (x*y) r3 := by
  let φ := quotientMap (pivot 4)
  let g := x^2 * Y^4
  have id : g*r3*g⁻¹ = pivot 4 * (x*y)⁻¹ := by decide +kernel
  have eq : φ g * φ r3 * (φ g)⁻¹ = (φ (x*y))⁻¹ := by
    calc
      _ = φ (g*r3*g⁻¹) := by simp only [map_mul,map_inv]
      _ = _ := by rw [id,map_mul,show φ (pivot 4) = 1 from quotientMap_relator _,one_mul,map_inv]
  exact ⟨(φ g)⁻¹,Or.inr (by change φ r3 = _; rw [← eq]; group)⟩

/-- U は b₄ を消すと w と符号付き共役、xy を消すと b₄ と符号付き共役とする。
V=xy を選んだ四条件のうち、残るのは U を消す商でのひとつの検査。 -/
theorem xy_slice_iff {w u : F} (left : Modulo (pivot 4) w u) (right : Modulo (x*y) u (pivot 4)) :
    (Modulo (pivot 4) w u ∧ Modulo u (pivot 4) (x*y) ∧
      Modulo (x*y) u (pivot 4) ∧ Modulo (pivot 4) (x*y) r3) ↔ Modulo u (pivot 4) (x*y) :=
  ⟨fun h => h.2.1,fun h => ⟨left,h,right,xy_at_pivot⟩⟩

/-- g は任意の長さ。U=(g w g⁻¹)b₄⁻² を選べば上の二つの前提が自動で成立する。 -/
theorem conjugated_square_test (w : Word) (red : FreeGroup.IsReduced w)
    (same : FreeGroup.mk w / r3 ∈ AbelianKernelLifts.D) (g : F) :
    let b := pivot 4
    let u := (g * FreeGroup.mk w * g⁻¹) * b ^ (-2 : ℤ)
    Modulo u b (x*y) → Exact 3 (w,E3.2) E3 := by
  intro b u test
  apply (three_iff w red).mpr
  have hb : FreeGroup.mk E3.2 = b := by decide +kernel
  have hf : FreeGroup.mk f = r3 := by decide +kernel
  refine ⟨u,x*y,?_⟩
  rw [hb,hf]
  apply (xy_slice_iff ?_ ?_).mpr test
  · unfold Modulo
    dsimp only [u,b]
    simp only [map_mul,map_inv,map_zpow,quotientMap_relator,one_zpow,mul_one]
    exact ⟨_,Or.inl rfl⟩
  · apply signed_symm
    refine ⟨1,Or.inr ?_⟩
    dsimp only [u,b]
    simp only [map_mul,map_inv,map_zpow,one_mul,inv_one,mul_one,xy_image same]
    obtain ⟨m,hm⟩ := xy_image_power g
    obtain ⟨n,hn⟩ := xy_image_power (pivot 4)
    rw [hm,hn]
    group

/-- 高さ44の三回問題に対する、一つの商だけを用いる十分条件。 -/
def SquareQuestion44 : Prop :=
  ∃ w g, At44 w ∧ Modulo ((g * FreeGroup.mk w * g⁻¹) * (pivot 4)^(-2 : ℤ)) (pivot 4) (x*y)

theorem three_of_square : SquareQuestion44 → Question44 3 := by
  rintro ⟨w,g,hw,test⟩
  exact ⟨w,hw,conjugated_square_test w hw.1 hw.2.2.1 g test⟩

-- changed_pivot_models.csv の p=11, X=(3,0;0,4), Y=(4,1;3,1) の射影直線への作用。
def model11 : F →* Equiv.Perm (Fin 12) := FreeGroup.lift fun i =>
  if i = 0 then [1,9,4,3,5].formPerm * [2,7,8,6,10].formPerm
  else [0,1,4,3,9,8].formPerm * [2,6,10,7,11,5].formPerm

/-- 前回の具体例では g=1 を含む model11 の核の全ての g を除外できる。 -/
theorem exceptional_square_obstruction (g : F) (hg : model11 g = 1) :
    ¬ Modulo ((g * FirstConjugacy.exceptional * g⁻¹) * (pivot 4)^(-2 : ℤ)) (pivot 4) (x*y) := by
  have eq : model11 FirstConjugacy.exceptional = model11 (pivot 4)^2 := Equiv.ext (by decide +kernel)
  have kill : model11 ((g * FirstConjugacy.exceptional * g⁻¹) * (pivot 4)^(-2 : ℤ)) = 1 := by
    rw [map_mul,map_mul,map_mul,map_inv,map_zpow,hg,eq]
    group
  have three : model11 (pivot 4)^3 = 1 := Equiv.ext (by decide +kernel)
  have nontrivial : model11 (x*y)^3 ≠ 1 := fun h =>
    (by decide +kernel : (model11 (x*y)^3) (0 : Fin 12) ≠ 0) (DFunLike.congr_fun h 0)
  exact fun test => FirstConjugacy.separated_by_power three nontrivial
    (PrimitiveSlice.relator_image model11 kill test)

theorem exceptional_unconjugated :
    ¬ Modulo (FirstConjugacy.exceptional * (pivot 4)^(-2 : ℤ)) (pivot 4) (x*y) := by
  simpa using exceptional_square_obstruction 1 (map_one _)

/-- m4, m5 を二組挿入すれば、任意の帰還列を第二行右乗算が3回以上の列としても表せる。 -/
theorem reaches_iff_from_three {p q : WordState} (hp : ReducedState p) :
    Reaches p q ↔ ∃ n, Exact (n+3) p q := by
  constructor
  · rintro ⟨ms,walk⟩
    have loop : wordRun [.m4,.m5] p = p := by
      rw [wordRun_canonical _ p hp]
      obtain ⟨a,b⟩ := p
      change ((FreeGroup.mk a).toWord,(FreeGroup.mk b * FreeGroup.mk a * (FreeGroup.mk a)⁻¹).toWord) = _
      rw [mul_inv_cancel_right,FreeGroup.toWord_mk,FreeGroup.toWord_mk,hp.1.reduce_eq,hp.2.reduce_eq]
    refine ⟨secondMixCount ms + 1,[.m4,.m5] ++ ([.m4,.m5] ++ ms),?_,?_⟩
    · simp [secondMixCount,Nat.add_assoc]
    · rw [wordRun_append,loop,wordRun_append,loop,walk]
  · rintro ⟨_,ms,_,walk⟩
    exact ⟨ms,walk⟩

theorem return44_iff : (∃ w, At44 w ∧ Reaches (w,E3.2) E3) ↔ ∃ n, Question44 (n+3) := by
  constructor
  · rintro ⟨w,hw,walk⟩
    have rb : FreeGroup.IsReduced E3.2 := FreeGroup.IsReduced.of_reduce_eq (by decide +kernel)
    obtain ⟨n,path⟩ := (reaches_iff_from_three (p := (w,E3.2)) ⟨hw.1,rb⟩).mp walk
    exact ⟨n,w,hw,path⟩
  · rintro ⟨_,w,hw,ms,_,walk⟩
    exact ⟨w,hw,ms,walk⟩

/-- 同じ回数別の問いを、始点 S からの元の到達問題にも適用する。 -/
theorem goal_iff_tests : Goal ↔ ∃ n, Tests (n+2) (FreeGroup.mk f) (FreeGroup.mk S.2)
    (FreeGroup.mk E3.2) (FreeGroup.mk f) := by
  have hs : ReducedState S := by
    constructor <;> apply FreeGroup.IsReduced.of_reduce_eq <;> decide +kernel
  have ht : ReducedState E3 := by
    constructor <;> apply FreeGroup.IsReduced.of_reduce_eq <;> decide +kernel
  exact (reaches_iff_from_three hs).trans (exists_congr fun n => exact_iff_tests (n+2) hs ht)

end AK3.E3ReturnQuestion.SecondMixQuestion
