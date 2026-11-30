import FirstCollision
import EdgeObservations

/-! 符号付き辺数の残りから必要な歩数を下から評価し、高さ30以下を列挙する。 -/
namespace AK3.E3ReturnQuestion.EndpointEnumeration

open Verify AtomicSemantics Candidate.AK3AtomicInvariants AbelianKernelLifts UniformRouteQuestion
open FirstCollision

private abbrev Site := ℤ × ℤ
private abbrev Weight := EdgeObservations.Weight Site

-- y の3歩の軌道 (余りと第二座標で番号付け) を y の4歩の軌道に全単射で対応させる。
private def shuffle (m k : ℤ) := 100*(k/100) + (m*(k%100))%100

private def cross (m n p : ℤ) (z : Site) : Site :=
  let k := shuffle p (m*z.2 + z.1%m)
  (n*(z.1/m) + k%n, k/n)

private theorem unshuffle (k : ℤ) : shuffle 53 (shuffle 17 k) = k ∧ shuffle 17 (shuffle 53 k) = k := by
  have small (t : ℤ) : t%100/100 = 0 := Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
  have table : ∀ r : Fin 100,
      (53*((17*(r.val : ℤ))%100))%100 = r.val ∧ (17*((53*(r.val : ℤ))%100))%100 = r.val := by decide +kernel
  let r : Fin 100 := ⟨(k%100).toNat,by omega⟩
  have hr : (r.val : ℤ) = k%100 := by dsimp [r]; omega
  have eq := table r
  rw [hr] at eq
  simp [shuffle,Int.add_ediv_of_dvd_left,small,eq.1,eq.2,Int.mul_ediv_add_emod]

private theorem uncross {m n p q : ℤ} (hm : 0 < m) (hn : 0 < n)
    (h : ∀ k, shuffle q (shuffle p k) = k) (z : Site) :
    cross n m q (cross m n p z) = z := by
  obtain ⟨a,b⟩ := z
  have remdiv (n a : ℤ) (hn : 0 < n) : a%n/n = 0 :=
    Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ (ne_of_gt hn)) (Int.emod_lt_of_pos _ hn)
  simp [cross,Int.add_ediv_of_dvd_left,ne_of_gt hm,ne_of_gt hn,remdiv _ _ hn,remdiv _ _ hm,
    Int.mul_ediv_add_emod,h]

private def forward (i : Fin 2) : Equiv.Perm Site :=
  if i = 0 then
    ⟨cross 3 4 17,cross 4 3 53,uncross (by decide) (by decide) (fun k => (unshuffle k).1),
      uncross (by decide) (by decide) (fun k => (unshuffle k).2)⟩
  else ⟨fun z => (z.1+1,z.2),fun z => (z.1-1,z.2),by intro z; simp,by intro z; simp⟩

private theorem rel : EdgeObservations.base forward r3 = 1 := by
  apply Equiv.ext
  intro z
  change cross 3 4 17 ((cross 4 3 53 (z.1+1+1+1+1,z.2)).1-1-1-1,(cross 4 3 53 (z.1+1+1+1+1,z.2)).2) = z
  have h : cross 4 3 53 (z.1+4,z.2) = ((cross 4 3 53 z).1 + 3,(cross 4 3 53 z).2) := by
    simp [cross]; omega
  rw [show z.1+1+1+1+1 = z.1+4 by omega,h]
  rw [show (cross 4 3 53 z).1+3-1-1-1 = (cross 4 3 53 z).1 by omega]
  exact uncross (m := 4) (n := 3) (by decide) (by decide) (fun k => (unshuffle k).2) z

private abbrev Atom := (Fin 2 × Site) × Bool
private def rev (e : Atom) : Atom := (e.1,!e.2)
private def value (a : Weight) (e : Atom) := if e.2 then a e.1.1 e.1.2 else -a e.1.1 e.1.2
local notation "next" => EdgeObservations.next forward
local notation "score" => EdgeObservations.score forward
private def atom (l : Letter) (z : Site) : Atom := ((l.1,if l.2 then z else next l z),l.2)
private theorem val_atom (a : Weight) (l : Letter) (z : Site) :
    value a (atom l z) = EdgeObservations.cost forward a l z := by cases l with | mk i b => cases b <;> rfl
private theorem val_rev (a : Weight) (e : Atom) : value a (rev e) = -value a e := by
  obtain ⟨k,b⟩ := e; cases b <;> simp [value,rev]

-- 未通過の辺を1個消す。要求されていない辺を通れば、その逆向きが新しい要求になる。
private def pay (r : List Atom) (e : Atom) := if e ∈ r then r.erase e else rev e :: r
private def total (a : Weight) (r : List Atom) := (r.map (value a)).sum
private def clean (r : List Atom) := ∀ e ∈ r, rev e ∉ r

private theorem pay_total (a : Weight) (r : List Atom) (e : Atom) :
    total a (pay r e) = total a r - value a e := by
  unfold pay
  split
  · rename_i h
    have eq := ((List.perm_cons_erase h).map (value a)).sum_eq
    change total a r = value a e + total a (r.erase e) at eq
    omega
  · simp [total,val_rev]; omega

private theorem pay_clean {r : List Atom} (hc : clean r) (e : Atom) : clean (pay r e) := by
  unfold pay
  split
  · intro k hk h
    exact hc k (List.mem_of_mem_erase hk) (List.mem_of_mem_erase h)
  · rename_i miss
    intro k hk h
    simp only [List.mem_cons] at hk h
    have twice (a : Atom) : rev (rev a) = a := by simp [rev]
    rcases hk with rfl | hk
    · rw [twice] at h
      rcases h with eq | h
      · have p := congrArg Prod.snd eq
        exact (by decide : ∀ b : Bool, b ≠ !b) e.2 p
      · exact miss h
    · rcases h with eq | h
      · have := congrArg rev eq
        rw [twice,twice] at this
        exact miss (this ▸ hk)
      · exact hc k hk h

private def trace : Word → Site → List Atom
  | [], _ => []
  | l::w, z => atom l z :: trace w (next l z)
private theorem trace_score (a : Weight) (w : Word) (z : Site) : total a (trace w z) = score a w z := by
  induction w generalizing z with
  | nil => simp [total,trace]
  | cons l w ih =>
    change value a (atom l z) + total a (trace w (next l z)) = _
    rw [val_atom,ih,EdgeObservations.score_cons]

private theorem length_bound (r : List Atom) (hc : clean r) (w : Word) (z : Site)
    (same : ∀ a, total a r = score a w z) : r.length ≤ w.length := by
  let a : Weight := fun i z => if ((i,z),true) ∈ r then 1 else -1
  have full (e : Atom) (he : e ∈ r) : value a e = 1 := by
    obtain ⟨⟨i,v⟩,b⟩ := e
    cases b
    · have h : ((i,v),true) ∉ r := hc _ he
      simp [value,a,h]
    · simp [value,a,he]
  have paid : total a r = r.length := by
    simp [total,List.map_congr_left full]
  have bound (u : Word) (v : Site) : score a u v ≤ u.length := by
    induction u generalizing v with
    | nil => simp
    | cons l u ih =>
      have one : value a (atom l v) ≤ 1 := by unfold value; dsimp [a]; split <;> split <;> decide
      rw [val_atom] at one
      rw [EdgeObservations.score_cons,List.length_cons]
      have := ih (next l v)
      omega
  have := bound w z
  rw [← same,paid] at this
  exact_mod_cast this

private def letters : List Letter := [(0,true),(0,false),(1,true),(1,false)]
private def inverse (l : Letter) : Letter := (l.1,!l.2)
private def found (r : List Atom) : List Word := if r.isEmpty then [[]] else []

-- 高さの上限までの全長を一度に調べる。末尾に残りの辺があればその語を採らない。
private def walk : ℕ → Site → Option Letter → List Atom → List Word
  | 0, _, _, r => found r
  | fuel+1, z, ban, r =>
    if fuel+1 < r.length then [] else
      found r ++ letters.flatMap fun l =>
        if ban = some l then [] else
          (walk fuel (next l z) (some (inverse l)) (pay r (atom l z))).map (l::·)

private theorem cover (fuel : ℕ) (z : Site) (ban : Option Letter) (r : List Atom) (w : Word)
    (len : w.length ≤ fuel) (red : FreeGroup.IsReduced w)
    (legal : ∀ l ∈ w.head?, ban ≠ some l) (hc : clean r)
    (same : ∀ a, total a r = score a w z) : w ∈ walk fuel z ban r := by
  induction fuel generalizing z ban r w with
  | zero =>
    have h := List.length_eq_zero_iff.mp (Nat.le_zero.mp len)
    have room := length_bound r hc w z same
    have empty : r = [] := List.length_eq_zero_iff.mp (by simpa [h] using room)
    simp [walk,found,empty,h]
  | succ n ih =>
    have room := length_bound r hc w z same
    rw [walk,ite_eq_right (by omega)]
    cases w with
    | nil => simp [found,List.length_eq_zero_iff.mp (Nat.le_zero.mp room)]
    | cons l w =>
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      have letter : l ∈ letters := by obtain ⟨i,b⟩ := l; fin_cases i <;> cases b <;> decide
      refine ⟨l,letter,?_⟩
      rw [ite_eq_right (legal l (by simp))]
      apply List.mem_map_of_mem
      apply ih
      · simpa using len
      · exact red.tail
      · intro k hk
        cases w with
        | nil => simp at hk
        | cons j w =>
          have eq : j = k := by simpa using hk
          subst k
          have pair := (FreeGroup.isReduced_cons_cons.mp red).1
          intro h
          have bad := Option.some.inj h
          subst j
          exact (by decide : ∀ b : Bool, b ≠ !b) l.2 (pair rfl)
      · exact pay_clean hc _
      · intro a
        rw [pay_total,same,EdgeObservations.score_cons, val_atom]
        omega

private def origin : Site := (113,23)

private theorem in_walk {w t : Word} {fuel : ℕ} (red : FreeGroup.IsReduced w) (len : w.length ≤ fuel)
    (hc : clean (trace t origin)) (same : FreeGroup.mk w / FreeGroup.mk t ∈ D) :
    w ∈ walk fuel origin none (trace t origin) := by
  apply cover _ _ _ _ _ len red (by simp) hc
  intro a
  rw [trace_score,(EdgeObservations.observations forward rel a origin same).1]

private theorem clean_first : clean (trace E3.1 origin) := by unfold clean; decide +kernel
private theorem clean_second : clean (trace E3.2 origin) := by unfold clean; decide +kernel

/-- 第一語 f に対する辺数検査を通る、指定長以下の自由簡約語の候補。 -/
def firstCandidates (fuel : ℕ) : List Word := walk fuel origin none (trace f origin)

theorem mem_firstCandidates {w : Word} {fuel : ℕ} (red : FreeGroup.IsReduced w) (len : w.length ≤ fuel)
    (same : FreeGroup.mk w / FreeGroup.mk f ∈ D) : w ∈ firstCandidates fuel :=
  in_walk red len clean_first same

/-- 最初の一文字を指定して列挙を分割する。 -/
def firstBranch (fuel : ℕ) (l : Letter) : List Word :=
  (walk fuel (next l origin) (some (inverse l)) (pay (trace f origin) (atom l origin))).map (l::·)

theorem firstCandidates_split (fuel : ℕ) (long : 9 ≤ fuel+1) :
    firstCandidates (fuel+1) =
      firstBranch fuel (0,true) ++ (firstBranch fuel (0,false) ++
        (firstBranch fuel (1,true) ++ firstBranch fuel (1,false))) := by
  have len : (trace f origin).length = 9 := rfl
  unfold firstCandidates
  rw [walk,ite_eq_right (by omega)]
  change [] ++ ([_,_,_,_] : List Letter).flatMap (firstBranch fuel) = _
  simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem first_list : walk 19 origin none (trace E3.1 origin) = [E3.1] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem second_list : walk 21 origin none (trace E3.2 origin) =
    [E3.2,landing₁.2,landing₂.2] := by decide +kernel

/-- 第二語の長さと無関係に、第一語が19文字以内なら f と一致する。 -/
theorem first_eq_of_length {w : Word} (red : FreeGroup.IsReduced w) (len : w.length ≤ 19)
    (same : FreeGroup.mk w / FreeGroup.mk f ∈ D) : w = f := by
  have h := in_walk red len clean_first same
  change w = E3.1
  simpa only [first_list,List.mem_singleton] using h

/-- 高さ30以下では、F/[K,K] で一致する自由簡約語対は E₃ と二つの高さ30の語対で尽きる。 -/
theorem classify (s : WordState) (red : ReducedState s) (low : height s ≤ 30)
    (h₁ : (evalState s).1 / (evalState E3).1 ∈ D) (h₂ : (evalState s).2 / (evalState E3).2 ∈ D) :
    s = E3 ∨ s = landing₁ ∨ s = landing₂ := by
  obtain ⟨⟨l,_⟩,⟨r,_⟩⟩ := ShortEndpoint.component_bounds s h₁ h₂
  change s.1.length + s.2.length ≤ 30 at low
  have first := first_eq_of_length red.1 (by omega) h₁
  have second := in_walk red.2 (by omega : s.2.length ≤ 21) clean_second h₂
  rw [second_list] at second
  simp only [List.mem_cons,List.not_mem_nil,or_false] at second
  rcases second with eq | eq | eq
  · exact Or.inl (Prod.ext first eq)
  · exact Or.inr (Or.inl (Prod.ext first eq))
  · exact Or.inr (Or.inr (Prod.ext first eq))

/-- 途中の高さと手数は無制限。高さ30以下で同じ像に届く列の存在は主問と同値。 -/
theorem goal_iff_height30 : Goal ↔ ∃ ms : List Move, Matches 1 ms ∧ height (wordRun ms S) ≤ 30 := by
  constructor
  · rintro ⟨ms,hit⟩
    exact ⟨ms,(fixed_route_iff ms).mpr hit 1,by rw [hit]; decide⟩
  · rintro ⟨ms,ok,low⟩
    have red : ReducedState S := by constructor <;> apply FreeGroup.IsReduced.of_reduce_eq <;> decide +kernel
    have cases' := classify _ (wordRun_reduced ms S red) low ok.1 ok.2
    apply goal_iff_first_signed.mpr
    refine ⟨ms,ok,?_⟩
    rcases cases' with h | h | h <;> rw [h] <;> exact signed_refl _

/-- 商での一致を前提にすれば、第二語の長さにかかわらず、第一語20文字以下で十分。 -/
theorem goal_iff_first_length : Goal ↔
    ∃ ms : List Move, Matches 1 ms ∧ (wordRun ms S).1.length ≤ 20 := by
  constructor
  · rintro ⟨ms,hit⟩
    exact ⟨ms,(fixed_route_iff ms).mpr hit 1,by rw [hit]; decide⟩
  · rintro ⟨ms,ok,short⟩
    have red : ReducedState S := by constructor <;> apply FreeGroup.IsReduced.of_reduce_eq <;> decide +kernel
    have parity := ShortEndpoint.same_parity ok.1
    change (wordRun ms S).1.length % 2 = 1 at parity
    have eq := first_eq_of_length (wordRun_reduced ms S red).1 (by omega) ok.1
    apply goal_iff_first_signed.mpr
    refine ⟨ms,ok,?_⟩
    change SignedConj (FreeGroup.mk (wordRun ms S).1) r3
    rw [eq]
    exact signed_refl _

theorem not_goal_iff_height32 : ¬ Goal ↔
    ∀ ms : List Move, Matches 1 ms → 32 ≤ height (wordRun ms S) := by
  constructor
  · intro no ms ok
    have long : 20 < (wordRun ms S).1.length := by
      by_contra! small
      exact no (goal_iff_first_length.mpr ⟨ms,ok,small⟩)
    have second := (ShortEndpoint.component_bounds _ ok.1 ok.2).2.1
    change 32 ≤ (wordRun ms S).1.length + (wordRun ms S).2.length
    omega
  · intro high
    rintro ⟨ms,hit⟩
    have h := high ms ((fixed_route_iff ms).mpr hit 1)
    rw [hit] at h
    exact (by decide : ¬ 32 ≤ height E3) h

end AK3.E3ReturnQuestion.EndpointEnumeration
