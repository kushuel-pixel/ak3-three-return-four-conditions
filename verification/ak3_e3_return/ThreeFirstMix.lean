import Cyclic13Landing

/-! # 第一行への右乗算がちょうど3回の経路
共役・反転・第二行への右乗算の回数と途中の語長には上限を置かない。
3回の中央で第一語が u から v に変わる。その時の商群テストを元の14操作から導く。 -/
namespace AK3.E3ReturnQuestion.ThreeFirstMix

open Verify AtomicSemantics Candidate.AK3AtomicInvariants Candidate.AK3TwoMix Cyclic13
open Verify.ReducedWords (xLetter yLetter)

def ExactThree (q : WordState) : Prop :=
  ∃ ms, FirstMixCount ms = 3 ∧ wordRun ms S = q

def shortTarget : WordState := (f, [xLetter, yLetter])

private def shorten : List Move := [.m12,.m12,.m12,.m12,.m11,.m5,.m10,.m13,.m13,.m13,.m10]
private def restore : List Move := [.m11,.m12,.m12,.m12,.m11,.m4,.m10,.m13,.m13,.m13,.m13]

def shortToOuter : List Move := restore ++ fromE3 ++ [.m4]

theorem wordRun_append (a b : List Move) (s : WordState) :
    wordRun (a ++ b) s = wordRun b (wordRun a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons m a ih => exact ih _

private theorem transfer {q t : WordState} (suffix : List Move)
    (h0 : FirstMixCount suffix = 0) (ht : wordRun suffix q = t) :
    ExactThree q → ExactThree t := by
  rintro ⟨ms,hc,hs⟩
  exact ⟨ms ++ suffix, by rw [count_append,hc,h0], by rw [wordRun_append,hs,ht]⟩

theorem outer_to_short_zero : ∃ ms, FirstMixCount ms = 0 ∧ wordRun ms outer = shortTarget := by
  exact ⟨[.m5] ++ backToE3 ++ shorten, by decide +kernel, by decide +kernel⟩

theorem outer_iff_short : ExactThree outer ↔ ExactThree shortTarget := by
  constructor
  · obtain ⟨ms,h0,ht⟩ := outer_to_short_zero
    exact transfer ms h0 ht
  · apply transfer shortToOuter <;> decide +kernel

theorem split_at_mix (ms : List Move) (j : Nat) (hj : j < FirstMixCount ms) :
    ∃ pre m post, ms = pre ++ m :: post ∧ FirstMixCount pre = j ∧ (m = .m2 ∨ m = .m3) := by
  induction ms generalizing j with
  | nil => simp [FirstMixCount] at hj
  | cons m ms ih =>
    by_cases h : IsFirstMix m = true
    · have count : FirstMixCount (m :: ms) = 1 + FirstMixCount ms := by simp [FirstMixCount,h]
      rw [count] at hj
      cases j with
      | zero =>
        exact ⟨[],m,ms,rfl,rfl,by cases m <;> simp_all [IsFirstMix]⟩
      | succ j =>
        obtain ⟨p,k,t,e,c,mix⟩ := ih j (by omega)
        exact ⟨m::p,k,t,congrArg (List.cons m) e,by simp [FirstMixCount,h,c,Nat.add_comm],mix⟩
    · have count : FirstMixCount (m :: ms) = FirstMixCount ms := by simp [FirstMixCount,h]
      obtain ⟨p,k,t,e,c,mix⟩ := ih j (by omega)
      exact ⟨m::p,k,t,congrArg (List.cons m) e,by simp [FirstMixCount,h,c],mix⟩

theorem split_three (ms : List Move) (h : FirstMixCount ms = 3) :
    ∃ pre m post, ms = pre ++ m :: post ∧ FirstMixCount pre = 1 ∧
      (m = .m2 ∨ m = .m3) ∧ FirstMixCount post = 1 := by
  obtain ⟨pre,m,post,rfl,c,hm⟩ := split_at_mix ms 1 (by omega)
  refine ⟨pre,m,post,rfl,c,hm,?_⟩
  rcases hm with rfl | rfl <;> simp [count_append,c,FirstMixCount,IsFirstMix] at h <;> omega

/-- 元の入口に対する問いを、短い終点での中央の一手の存在と同値にする。 -/
theorem outer_iff_middle :
    ExactThree outer ↔ ∃ pre m post, FirstMixCount pre = 1 ∧ (m = .m2 ∨ m = .m3) ∧
      FirstMixCount post = 1 ∧ wordRun (pre ++ m :: post) S = shortTarget := by
  rw [outer_iff_short]
  constructor
  · rintro ⟨ms,count,arrival⟩
    obtain ⟨p,m,t,rfl,l,h,r⟩ := split_three ms count
    exact ⟨p,m,t,l,h,r,arrival⟩
  · rintro ⟨p,m,t,l,h,r,arrival⟩
    refine ⟨_,?_,arrival⟩
    rcases h with rfl | rfl <;> simp [count_append,l,r,FirstMixCount,IsFirstMix]

private def undo : Move → Move
  | .m0 => .m0 | .m1 => .m1 | .m2 => .m3 | .m3 => .m2 | .m4 => .m5 | .m5 => .m4
  | .m6 => .m7 | .m7 => .m6 | .m8 => .m9 | .m9 => .m8
  | .m10 => .m11 | .m11 => .m10 | .m12 => .m13 | .m13 => .m12

def reversePath : List Move → List Move
  | [] => []
  | m :: ms => reversePath ms ++ [undo m]

private theorem count_reverse (ms : List Move) : FirstMixCount (reversePath ms) = FirstMixCount ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    cases m <;> simp [reversePath,count_append,ih,undo,FirstMixCount,IsFirstMix,Nat.add_comm]

variable {H : Type*} [Group H]
private theorem step_undo (a b : H) (m : Move) (s : H × H) :
    stepH a b (undo m) (stepH a b m s) = s := by
  rcases s with ⟨r,t⟩
  cases m <;> simp [stepH,undo,mul_assoc]

private theorem run_reverse (a b : H) (ms : List Move) (s : H × H) :
    runH a b (reversePath ms) (runH a b ms s) = s := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih => simp only [reversePath,runH_append,runH,ih,step_undo]

private theorem one_mix (a b w : H) (ms : List Move) (count : FirstMixCount ms = 1) :
    SignedConj w (runH a b ms (1,w)).1 := by
  have ph := phase_run a b w ms 0 (1,w) ⟨rfl,signed_refl w⟩
  simpa only [count,Nat.zero_add,PhaseInv] using ph

def project (h : F →* H) (s : WordState) : H × H :=
  (h (evalState s).1,h (evalState s).2)

private theorem project_run (h : F →* H) (ms : List Move) (s : WordState) :
    runH (h x) (h y) ms (project h s) = project h (wordRun ms s) := by
  simpa only [project,eval_wordRun] using
    (map_groupRun h ms (evalState s).1 (evalState s).2).symm

/-- 第一行右乗算が一度の片道だけでも、片端の第一語が消えれば反対端の第一語の共役類が決まる。 -/
theorem one_mix_ends (h : F →* H) {ms : List Move} {w z : WordState}
    (count : FirstMixCount ms = 1) (arr : wordRun ms w = z) :
    ((project h w).1 = 1 → SignedConj (project h w).2 (project h z).1) ∧
    ((project h z).1 = 1 → SignedConj (project h z).2 (project h w).1) := by
  have walk := (project_run h ms w).trans (congrArg (project h) arr)
  have back := run_reverse (h x) (h y) ms (project h w)
  rw [walk] at back
  constructor
  · intro kill
    have start : project h w = (1,(project h w).2) := Prod.ext kill rfl
    have test := one_mix (h x) (h y) (project h w).2 ms count
    rwa [← start,walk] at test
  · intro kill
    have finish : project h z = (1,(project h z).2) := Prod.ext kill rfl
    have test := one_mix (h x) (h y) (project h z).2 (reversePath ms) (by rwa [count_reverse])
    rwa [← finish,back] at test

/-- 実経路の中央の一手を挟む第一語を U,V とする。任意の群への任意の写像 h で、
f が消えれば両端から U,V の符号付き共役類が決まり、U または V が消えれば
反対側の像が f の符号付き共役類に入る。 -/
theorem middle_tests (h : F →* H) (pre post : List Move) (m : Move)
    (left : FirstMixCount pre = 1) (mid : m = .m2 ∨ m = .m3)
    (right : FirstMixCount post = 1) (arr : wordRun (pre ++ m :: post) S = shortTarget) :
    let u := (project h (wordRun pre S)).1
    let v := (project h (wordStep m (wordRun pre S))).1
    let r := h (FreeGroup.mk f)
    (r = 1 → SignedConj (h (FreeGroup.mk S.2)) u ∧ SignedConj (h (x*y)) v) ∧
    (u = 1 → SignedConj r v) ∧ (v = 1 → SignedConj r u) := by
  let a := h x
  let b := h y
  let r := h (FreeGroup.mk f)
  let s := h (FreeGroup.mk S.2)
  let t := h (x*y)
  let u := (project h (wordRun pre S)).1
  let d := (project h (wordRun pre S)).2
  let v := (project h (wordStep m (wordRun pre S))).1
  change (r = 1 → SignedConj s u ∧ SignedConj t v) ∧
    (u = 1 → SignedConj r v) ∧ (v = 1 → SignedConj r u)
  have hp : runH a b pre (r,s) = (u,d) := project_run h pre S
  have step : stepH a b m (u,d) = project h (wordStep m (wordRun pre S)) :=
    project_run h [m] (wordRun pre S)
  have product : (m = .m2 ∧ v = u*d) ∨ (m = .m3 ∧ v = u*d⁻¹) := by
    rcases mid with rfl | rfl
    · exact Or.inl ⟨rfl,(congrArg Prod.fst step).symm⟩
    · exact Or.inr ⟨rfl,(congrArg Prod.fst step).symm⟩
  have unchanged : (project h (wordStep m (wordRun pre S))).2 = d := by
    rcases mid with rfl | rfl <;> exact (congrArg Prod.snd step).symm
  have hq : runH a b post (v,d) = (r,t) := by
    have tail : wordRun post (wordStep m (wordRun pre S)) = shortTarget := by
      simpa only [wordRun_append,wordRun] using arr
    have eqTarget : evalState shortTarget = (FreeGroup.mk f, x*y) := by decide +kernel
    have pairEq : (v,d) = project h (wordStep m (wordRun pre S)) := Prod.ext rfl unchanged.symm
    calc
      _ = runH a b post (project h (wordStep m (wordRun pre S))) := congrArg _ pairEq
      _ = project h (wordRun post (wordStep m (wordRun pre S))) := project_run h post _
      _ = (r,t) := by rw [tail]; simp only [project,eqTarget]; rfl
  have hpBack : runH a b (reversePath pre) (u,d) = (r,s) := by rw [← hp,run_reverse]
  have hqBack : runH a b (reversePath post) (r,t) = (v,d) := by rw [← hq,run_reverse]
  constructor
  · intro hr
    have hu := one_mix a b s pre left
    have hv := one_mix a b t (reversePath post) (by rw [count_reverse,right])
    rw [← hr,hp] at hu
    rw [← hr,hqBack] at hv
    exact ⟨hu,hv⟩
  constructor
  · intro hu
    have hd := one_mix a b d (reversePath pre) (by rw [count_reverse,left])
    rw [← hu,hpBack] at hd
    rcases product with ⟨_, he⟩ | ⟨_, he⟩ <;> rw [hu,one_mul] at he
    · exact he ▸ signed_symm hd
    · exact he ▸ signed_inv (signed_symm hd)
  · intro hv
    have hd := one_mix a b d post right
    rw [← hv,hq] at hd
    rcases product with ⟨_, he⟩ | ⟨_, he⟩ <;> rw [hv] at he
    · have hu : u = d⁻¹ := by simpa [mul_assoc] using (congrArg (fun z => z*d⁻¹) he.symm)
      exact hu ▸ signed_inv (signed_symm hd)
    · have hu : u = d := by simpa [mul_assoc] using (congrArg (fun z => z*d) he.symm)
      exact hu ▸ signed_symm hd

/-! ### 中央の二つの巡回簡約長がともに6以下の場合（紙上の帰着と有限検算）

ここでの長さは x,X,y,Y で測った元の自由群の巡回簡約長。
U,V を中央の第一行の前後とし、各語を巡回簡約し、x 指数和が正になるように
個別に逆元を取る。共役・逆元で middle_tests の各条件は変わらない。

* f を消す商は B = ⟨x,y | X y³ x = y⁴⟩。最初のテストより、B で U は r₅、
  V は xy の符号付き共役。x 指数和は B に降りるので正向き化の後はどちらも +1。
  始点の二つの指数和ベクトルの行列式は1。14操作はその絶対値を保つ。
  中央では第一行に第二行を加減するので、中央前後の第一行同士でも行列式は ±1。
  よって U,V の y 指数和の差の絶対値は1。
* B の巡回 Britton 簡約形では、共役は安定文字の列を巡回させ、隣り合う
  安定文字の間で付随部分群の元を移す（HNN 共役定理）。折り返し
  x y^b X の b は法4、X y^c x の c は法3で保たれる。r₅ は安定文字3個で
  両剰余は b=-5≡3 (mod 4), c=5≡2 (mod 3)。xy は安定文字1個。
* 6文字以下の正向き自由巡回語には安定文字が1個か3個しかない。5個なら両符号を
  隔てる y または Y が巡回上少なくとも2個必要。3個の場合、二つの折り返しには
  それぞれ1～2文字が入り、どちらも Britton 短縮できない。
  従って V は xy^k の巡回置換。U は x y^a x y^b X y^c の巡回置換で、
  b=-1、c=-1 または2。長さ制限から U が4類、V が11類、行列式条件で8組。
* 各組ごとに h(U)=1 かつ h(V) と h(f) の位数が違う置換表現を与える。
  middle_tests の二番目と矛盾する。check_three_short.py が自由巡回語の全列挙と
  全8組の置換の積・位数を再計算する。最後の2組に使うのは270点の置換。

この段落の HNN 共役定理の適用と8組の計算は Lean 定理 middle_tests の外で行う。
両中央語がともに6以下の枝を排除する。中央のどちらかが7以上の経路はこの判定の範囲外。

巡回 Britton 剰余の既存の適用例：
https://github.com/kushuel-pixel/vesta-lean-verification/blob/128bb48f4458dedaf36d961afbfc8afca9a60800/research/ak3-central-edges/2026-11-21/AK3_S_E3_connection_results.md
-/
end AK3.E3ReturnQuestion.ThreeFirstMix
