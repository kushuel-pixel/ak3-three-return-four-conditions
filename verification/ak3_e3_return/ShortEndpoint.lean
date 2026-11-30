import UniformRouteQuestion
import ConjugatorLabels
import EdgeObservations

/-! F/[K,K] で目標と一致する短い二語を、19点上の歩道の符号付き辺数で判定する。 -/
namespace AK3.E3ReturnQuestion.ShortEndpoint

open Verify AtomicSemantics Candidate.AK3AtomicInvariants AbelianKernelLifts UniformRouteQuestion
open scoped commutatorElement

private abbrev Site := ZMod 19
private abbrev Weight := Fin 2 → Site → ℤ

/-- 左から語を読むと x は14倍、y は1を足す。3×14=4 (mod 19)。 -/
private def forward (i : Fin 2) : Equiv.Perm Site :=
  if i = 0 then
    { toFun := fun z => 14*z, invFun := fun z => 15*z,
      left_inv := by decide +kernel, right_inv := by decide +kernel }
  else
    { toFun := fun z => z+1, invFun := fun z => z-1,
      left_inv := by decide +kernel, right_inv := by decide +kernel }

local notation "next" => EdgeObservations.next forward
local notation "cost" => EdgeObservations.cost forward
local notation "score" => EdgeObservations.score forward
local notation "finish" => EdgeObservations.finish forward
private abbrev score_cons := EdgeObservations.score_cons forward
private abbrev finish_cons := EdgeObservations.finish_cons forward
private theorem relation : EdgeObservations.base forward r3 = 1 := Equiv.ext (by decide +kernel)

/-- 各辺を正の生成元の向きで識別し、目標がそれを通る向きも記録する。 -/
private def edges : Word → Site → List ((Fin 2 × Site) × Bool)
  | [], _ => []
  | l::w, z =>
    let t := next l z
    ((l.1,if l.2 then z else t),l.2) :: edges w t

private def weightFor (target : Word) : Weight := fun i z =>
  let es := edges target 1
  if ((i,z),true) ∈ es then 1 else if ((i,z),false) ∈ es then -1 else 0

private theorem cost_le (target : Word) (l : Letter) (z : Site) : cost (weightFor target) l z ≤ 1 := by
  obtain ⟨i,s⟩ := l
  cases s <;> simp only [EdgeObservations.cost,weightFor, Bool.false_eq_true, ite_false, ite_true] <;>
    split <;> first | decide | split <;> decide

private theorem score_le (target w : Word) (z : Site) : score (weightFor target) w z ≤ w.length := by
  induction w generalizing z with
  | nil => simp
  | cons l w ih =>
    rw [score_cons,List.length_cons]
    have step := cost_le target l z
    have tail := ih (next l z)
    omega

private def letters : List Letter := [(0,true),(0,false),(1,true),(1,false)]
private theorem mem_letters (l : Letter) : l ∈ letters := by
  obtain ⟨i,b⟩ := l
  fin_cases i <;> cases b <;> decide

/-- 一歩が満点の +1 に届かない分を残りの許容量から引く。 -/
private def paths (a : Weight) (stop : Site) : ℕ → Site → ℤ → List Word
  | 0,z,loss => if z = stop ∧ loss = 0 then [[]] else []
  | n+1,z,loss => letters.flatMap fun l =>
    let rest := loss - (1 - cost a l z)
    if 0 ≤ rest then (paths a stop n (next l z) rest).map (l :: ·) else []

private theorem mem_paths (target w : Word) (z stop : Site) (endAt : finish w z = stop) :
    w ∈ paths (weightFor target) stop w.length z (w.length - score (weightFor target) w z) := by
  induction w generalizing z with
  | nil =>
    have eq : z = stop := by simpa using endAt
    simp [paths,eq]
  | cons l w ih =>
    rw [finish_cons] at endAt
    apply List.mem_flatMap.mpr
    refine ⟨l,mem_letters l,?_⟩
    have loss : ((l::w).length : ℤ) - score (weightFor target) (l::w) z -
        (1-cost (weightFor target) l z) = w.length - score (weightFor target) w (next l z) := by
      rw [score_cons,List.length_cons]; push_cast; ring
    rw [loss,ite_eq_left (sub_nonneg.mpr (score_le target w (next l z)))]
    exact List.mem_map.mpr ⟨w,ih _ endAt,rfl⟩

private def Certified (t : Word) : Prop :=
  score (weightFor t) t 1 = t.length ∧ paths (weightFor t) (finish t 1) t.length 1 0 = [t]

private theorem first_cert : Certified E3.1 := by unfold Certified; decide +kernel
private theorem second_cert : Certified E3.2 := by unfold Certified; decide +kernel

private abbrev observations := @EdgeObservations.observations Site forward relation

private theorem shortest {w t : Word} (cert : Certified t) (same : FreeGroup.mk w / FreeGroup.mk t ∈ D) :
    t.length ≤ w.length ∧ (w.length ≤ t.length → w = t) := by
  let a := weightFor t
  obtain ⟨sc,endAt⟩ := observations a 1 same
  have full : score a w 1 = t.length := sc.trans cert.1
  have bound := score_le t w 1
  change score a w 1 ≤ _ at bound
  rw [full] at bound
  have lo : t.length ≤ w.length := by exact_mod_cast bound
  refine ⟨lo,fun hi => ?_⟩
  have len := le_antisymm hi lo
  have hit := mem_paths t w 1 (finish t 1) endAt
  change w ∈ paths a _ _ _ (_ - score a w 1) at hit
  rw [len,full,sub_self,cert.2] at hit
  simpa using hit

/-- F/[K,K] で両成分を合わせる語対は、第一語が9文字以上、第二語が11文字以上。
それぞれ最短の代表元は f と b₄ だけである。 -/
theorem component_bounds (s : WordState)
    (h₁ : (evalState s).1 / (evalState E3).1 ∈ D) (h₂ : (evalState s).2 / (evalState E3).2 ∈ D) :
    (9 ≤ s.1.length ∧ (s.1.length ≤ 9 → s.1 = E3.1)) ∧
    (11 ≤ s.2.length ∧ (s.2.length ≤ 11 → s.2 = E3.2)) :=
  ⟨shortest first_cert h₁, shortest second_cert h₂⟩

/-- 全ての高さ20以下の語対で、γ₂(K) を法とする一致はそのまま自由群の目標を与える。 -/
theorem unique_at_height20 (s : WordState) (low : height s ≤ 20)
    (h₁ : (evalState s).1 / (evalState E3).1 ∈ D) (h₂ : (evalState s).2 / (evalState E3).2 ∈ D) :
    s = E3 := by
  obtain ⟨⟨l,first⟩,⟨r,second⟩⟩ := component_bounds s h₁ h₂
  change s.1.length + s.2.length ≤ 20 at low
  exact Prod.ext (first (by omega)) (second (by omega))

/-- 実操作で手数と途中の高さを自由に取り、最後の照合を第2項だけで行う到達条件。 -/
theorem goal_iff_stage_two : Goal ↔
    ∃ ms : List Move, Matches 1 ms ∧ height (wordRun ms S) ≤ 20 := by
  constructor
  · rintro ⟨ms,hit⟩
    exact ⟨ms,(fixed_route_iff ms).mpr hit _,by rw [hit]; decide⟩
  · rintro ⟨ms,ok,low⟩
    exact ⟨ms,unique_at_height20 _ low ok.1 ok.2⟩

/-- 各正向き辺に別の整数重みを付け、始点 0 からの観測も同時に検査する。 -/
private def secondWeight : Weight := fun i z => ((1 + 19*i.val + z.val : ℕ) : ℤ)^2

private def walkScore (a : Weight) : Word → Site → ℤ
  | [], _ => 0
  | l::w, z => cost a l z + walkScore a w (next l z)

private theorem walkScore_eq (a : Weight) (w : Word) (z : Site) : walkScore a w z = score a w z := by
  induction w generalizing z with
  | nil => simp [walkScore]
  | cons l w ih => rw [walkScore,score_cons,ih]

private def parity : F →* Multiplicative (ZMod 2) := FreeGroup.lift fun _ => Multiplicative.ofAdd 1

private theorem parity_length (w : Word) : (parity (FreeGroup.mk w)).toAdd = (w.length : ZMod 2) := by
  induction w with
  | nil => simp [parity,FreeGroup.lift_mk]
  | cons l w ih =>
    have one : (cond l.2 (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2))⁻¹) =
        Multiplicative.ofAdd (1 : ZMod 2) := by cases l.2 <;> decide
    simp only [parity,FreeGroup.lift_mk,List.map_cons,List.prod_cons,one,List.length_cons,Nat.cast_succ]
    change 1 + (parity (FreeGroup.mk w)).toAdd = _
    rw [ih,add_comm]

/-- [K,K] を法として一致する語の長さは同じ偶奇を持つ。 -/
theorem same_parity {w t : Word} (same : FreeGroup.mk w / FreeGroup.mk t ∈ D) :
    w.length % 2 = t.length % 2 := by
  have kill : D ≤ parity.ker := Subgroup.commutator_le.mpr fun u _ v _ =>
    show parity ⁅u,v⁆ = 1 by simp [commutatorElement_def]
  have eq : parity (FreeGroup.mk w) = parity (FreeGroup.mk t) := by
    apply div_eq_one.mp
    rw [← map_div]
    exact kill same
  have obs := congrArg Multiplicative.toAdd eq
  rw [parity_length,parity_length] at obs
  exact congrArg ZMod.val obs

private def nearby (t : Word) (extra : ℕ) : List Word :=
  (paths (weightFor t) (finish t 1) (t.length+extra) 1 extra).filter fun w =>
    decide (FreeGroup.reduce w = w) && decide (walkScore secondWeight w 0 = walkScore secondWeight t 0)

private theorem near_first : nearby E3.1 2 = [] := by decide +kernel
private theorem near_second : nearby E3.2 2 = [] := by decide +kernel

private theorem short_reduced {w t : Word} (red : FreeGroup.IsReduced w) (cert : Certified t)
    (checked : nearby t 2 = [])
    (same : FreeGroup.mk w / FreeGroup.mk t ∈ D) (len : w.length ≤ t.length+3) : w = t := by
  by_cases low : w.length ≤ t.length
  · exact (shortest cert same).2 low
  have parityEq := same_parity same
  have size : w.length = t.length + 2 := by omega
  obtain ⟨sc,endAt⟩ := observations (weightFor t) 1 same
  have hit := mem_paths t w 1 (finish t 1) endAt
  rw [sc,cert.1,size] at hit
  have member : w ∈ nearby t 2 := by
    apply List.mem_filter.mpr
    exact ⟨by simpa using hit, by simp [red.reduce_eq,walkScore_eq,(observations secondWeight 0 same).1]⟩
  rw [checked] at member
  simp at member

/-- 自由簡約した語対では高さ21、22、23にも E₃ と異なる一致はない。 -/
theorem unique_at_height23 (s : WordState) (red : ReducedState s) (low : height s ≤ 23)
    (h₁ : (evalState s).1 / (evalState E3).1 ∈ D) (h₂ : (evalState s).2 / (evalState E3).2 ∈ D) :
    s = E3 := by
  obtain ⟨⟨l,_⟩,⟨r,_⟩⟩ := component_bounds s h₁ h₂
  change s.1.length + s.2.length ≤ 23 at low
  apply Prod.ext
  · apply short_reduced red.1 first_cert near_first h₁
    change s.1.length ≤ 9+3
    omega
  · apply short_reduced red.2 second_cert near_second h₂
    change s.2.length ≤ 11+3
    omega

theorem not_goal_iff_height_gap : ¬ Goal ↔
    ∀ ms : List Move, Matches 1 ms → 24 ≤ height (wordRun ms S) := by
  constructor
  · intro noRoute ms ok
    by_contra! small
    have rs : ReducedState S := by
      constructor <;> apply FreeGroup.IsReduced.of_reduce_eq <;> decide +kernel
    exact noRoute ⟨ms,unique_at_height23 _ (wordRun_reduced ms S rs) (by omega) ok.1 ok.2⟩
  · intro gap
    rintro ⟨ms,arrive⟩
    have high := gap ms ((fixed_route_iff ms).mpr arrive 1)
    rw [arrive] at high
    exact (by decide : ¬ 24 ≤ height E3) high

/-- 一段浅い F/K では、高さ11の (f,xy) が E₃ と同じ像を持つ。 -/
theorem stage_one_collision :
    let s : WordState := (f,[ReducedWords.xLetter,ReducedWords.yLetter])
    height s = 11 ∧ s ≠ E3 ∧ (evalState s).1 / (evalState E3).1 ∈ K ∧
      (evalState s).2 / (evalState E3).2 ∈ K := by
  dsimp only
  refine ⟨by decide,by decide,?_,?_⟩
  · simp [E3,evalState]
  · apply QuotientGroup.eq_iff_div_mem.mp
    change SurvivingPivots.q (x*y) = SurvivingPivots.q (SurvivingPivots.pivot 4)
    rw [ConjugatorLabels.endpoint_word]
    have h : SurvivingPivots.q r3 = 1 := quotientMap_relator r3
    simp [h]

end AK3.E3ReturnQuestion.ShortEndpoint
