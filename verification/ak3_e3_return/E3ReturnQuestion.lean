import Verify.AtomicSemantics

/-!
# AK(3) の高さ28への最後の帰還

局所の問い `Landing q` は「外から一手で q に入り、その後は28以下で E₃ に届くか」。
大域の問い `Goal` は「S から E₃ に届く有限操作列が存在するか」。高さは各手の後で
自由簡約した二語の長さの和。初期状態と終点も上限に含む。

検証環境は vesta-lean-verification の ad2ee72、Lean 4.35.0。
同リポジトリで `lake build Verify.AtomicSemantics` を実行した後、
`lake env lean /path/to/E3ReturnQuestion.lean` で検査できる。
-/
namespace AK3.E3ReturnQuestion

open Verify.AtomicSemantics
open Verify.ReducedWords (xLetter XLetter yLetter YLetter)

def f : Word := [XLetter] ++ List.replicate 3 yLetter ++ [xLetter] ++ List.replicate 4 YLetter

def secondWord (j : Nat) : Word :=
  [xLetter, xLetter] ++ List.replicate j YLetter ++ [XLetter] ++ List.replicate j yLetter

def S : WordState := (f, secondWord 5)
def E3 : WordState := (f, secondWord 4)

def height (s : WordState) : Nat := s.1.length + s.2.length

def peak : List Move → WordState → Nat
  | [], s => height s
  | m :: ms, s => max (height s) (peak ms (wordStep m s))

def Reaches (s t : WordState) : Prop := ∃ ms, wordRun ms s = t

def Capped (cap : Nat) (s t : WordState) : Prop :=
  ∃ ms, wordRun ms s = t ∧ peak ms s ≤ cap

/-- 未決の主問。操作数・途中の高さに上限はない。 -/
def Goal : Prop := Reaches S E3

/-- 外側の語対と一手を指定した入口。その一手の後は終点まで高さ28以下。 -/
def Entry (outside : WordState) (m : Move) : Prop :=
  28 < height outside ∧ Capped 28 (wordStep m outside) E3

/-- 着地点だけを指定する局所の問い。S からの到達は要求しない。 -/
def Landing (q : WordState) : Prop :=
  ∃ outside m, wordStep m outside = q ∧ Entry outside m

/-- 同じ外側の語対が、S からの経路の終点と E₃ 側の入口を兼ねる。 -/
def ReachableEntry : Prop := ∃ outside m, Reaches S outside ∧ Entry outside m

theorem landing_iff (q : WordState) :
    Landing q ↔ Capped 28 q E3 ∧ ∃ outside m, 28 < height outside ∧ wordStep m outside = q := by
  constructor
  · rintro ⟨outside, m, rfl, high, tail⟩
    exact ⟨tail, outside, m, high, rfl⟩
  · rintro ⟨tail, outside, m, high, rfl⟩
    exact ⟨outside, m, rfl, high, tail⟩

theorem height_le_peak (ms : List Move) (s : WordState) : height s ≤ peak ms s := by
  cases ms with
  | nil => exact le_rfl
  | cons m rest => exact le_max_left _ _

theorem entry_lands_low {outside : WordState} {m : Move} (h : Entry outside m) :
    height (wordStep m outside) ≤ 28 := by
  obtain ⟨ms, _, low⟩ := h.2
  exact (height_le_peak ms _).trans low

private theorem run_append (pre post : List Move) (s : WordState) :
    wordRun (pre ++ post) s = wordRun post (wordRun pre s) := by
  induction pre generalizing s with
  | nil => rfl
  | cons m pre ih => exact ih (wordStep m s)

/-- 任意の実経路をそのまま分割する。前半には高さ制限がなく、外出は何回でもよい。 -/
theorem split_last_entry (cap : Nat) (ms : List Move) (s : WordState)
    (endsLow : height (wordRun ms s) ≤ cap) :
    peak ms s ≤ cap ∨
    ∃ pre m post, ms = pre ++ m :: post ∧ cap < height (wordRun pre s) ∧
      peak post (wordStep m (wordRun pre s)) ≤ cap := by
  induction ms generalizing s with
  | nil => exact Or.inl endsLow
  | cons m ms ih =>
    rcases ih (wordStep m s) endsLow with low | ⟨pre, k, post, heq, high, suffixLow⟩
    · by_cases hs : height s ≤ cap
      · exact Or.inl (max_le hs low)
      · exact Or.inr ⟨[], m, ms, rfl, Nat.lt_of_not_ge hs, low⟩
    · exact Or.inr ⟨m :: pre, k, post, congrArg (List.cons m) heq, high, suffixLow⟩

/-- 不成立の可能性も含めて無条件に成り立つ二分。後ろ向きには前半・一手・後半を連結する。 -/
theorem goal_iff_low_or_entry : Goal ↔ Capped 28 S E3 ∨ ReachableEntry := by
  constructor
  · rintro ⟨ms, arrival⟩
    have endsLow : height (wordRun ms S) ≤ 28 := by rw [arrival]; decide
    rcases split_last_entry 28 ms S endsLow with low | ⟨pre, m, post, rfl, high, suffixLow⟩
    · exact Or.inl ⟨ms, arrival, low⟩
    · rw [run_append] at arrival
      exact Or.inr ⟨wordRun pre S, m, ⟨pre, rfl⟩, high, post, arrival, suffixLow⟩
  · rintro (⟨ms, arrival, _⟩ | ⟨outside, m, ⟨pre, arriveOutside⟩, _, post, tail, _⟩)
    · exact ⟨ms, arrival⟩
    · exact ⟨pre ++ m :: post, by rw [run_append, arriveOutside]; exact tail⟩

/-- 高さ28の分離は既報の有限計算との接続点。ここでは明示した引数として受け取る。 -/
theorem goal_iff_entry (separated28 : ¬ Capped 28 S E3) : Goal ↔ ReachableEntry := by
  rw [goal_iff_low_or_entry, or_iff_right separated28]

/-- 前半のどの状態からも、28以下だけでは E₃ に届かない。始点・最終状態を含む。 -/
def BeforeEComponent : List Move → WordState → Prop
  | [], s => ¬ Capped 28 s E3
  | m :: ms, s => ¬ Capped 28 s E3 ∧ BeforeEComponent ms (wordStep m s)

private theorem split_first_hit (ms : List Move) (s : WordState)
    (outsideComponent : ¬ Capped 28 s E3) (arrival : wordRun ms s = E3) :
    ∃ pre m post, ms = pre ++ m :: post ∧ BeforeEComponent pre s ∧
      Entry (wordRun pre s) m := by
  induction ms generalizing s with
  | nil =>
    have heq : s = E3 := arrival
    subst s
    exact False.elim (outsideComponent ⟨[], rfl, by decide⟩)
  | cons m ms ih =>
    by_cases nextIn : Capped 28 (wordStep m s) E3
    · have high : 28 < height s := by
        by_contra! low
        obtain ⟨suffix, arrived, bounded⟩ := nextIn
        exact outsideComponent ⟨m :: suffix, arrived, max_le low bounded⟩
      exact ⟨[], m, ms, rfl, outsideComponent, high, nextIn⟩
    · obtain ⟨pre, k, post, eqn, before, entry⟩ := ih (wordStep m s) nextIn arrival
      exact ⟨m :: pre, k, post, congrArg (List.cons m) eqn, ⟨outsideComponent, before⟩, entry⟩

/-- 最初に E₃ 側の低い成分に入る一手を選べる。そこから先は既存の低い経路に
置き換えられる。元の操作列の後半がそのまま低いことは必要ない。 -/
theorem goal_iff_first_entry (separated28 : ¬ Capped 28 S E3) :
    Goal ↔ ∃ pre m, BeforeEComponent pre S ∧ Entry (wordRun pre S) m := by
  constructor
  · rintro ⟨ms, arrival⟩
    obtain ⟨pre, m, _, _, before, entry⟩ := split_first_hit ms S separated28 arrival
    exact ⟨pre, m, before, entry⟩
  · rintro ⟨pre, m, _, entry⟩
    exact (goal_iff_entry separated28).2 ⟨_, m, ⟨pre, rfl⟩, entry⟩

/-- 不成立の必要十分条件。各入口の外側の語対に S から届く可能性を全て排除する。 -/
theorem no_route_iff (separated28 : ¬ Capped 28 S E3) :
    ¬ Goal ↔ ∀ outside m, Entry outside m → ¬ Reaches S outside := by
  constructor
  · intro h outside m entry reachable
    exact h ((goal_iff_entry separated28).2 ⟨outside, m, reachable, entry⟩)
  · intro h route
    obtain ⟨outside, m, reachable, entry⟩ := (goal_iff_entry separated28).1 route
    exact h outside m entry reachable

/-- 全14操作で保たれる性質から、無制限に長い前半にも使える排除を得る。 -/
theorem no_route_of_invariant (separated28 : ¬ Capped 28 S E3)
    (P : WordState → Prop) (start : P S)
    (closed : ∀ s m, P s → P (wordStep m s))
    (excluded : ∀ outside m, Entry outside m → ¬ P outside) : ¬ Goal := by
  have along (ms : List Move) (s : WordState) (hs : P s) : P (wordRun ms s) := by
    induction ms generalizing s with
    | nil => exact hs
    | cons m ms ih => exact ih _ (closed s m hs)
  apply (no_route_iff separated28).2
  rintro outside m entry ⟨ms, rfl⟩
  exact excluded _ m entry (along ms S start)

/-! ### 高さ28内の条件と、外から戻るときの条件を組み合わせる -/

/-- 28以下から28以下への一手に限って P が保たれる。 -/
def ClosedBelow28 (P : WordState → Prop) : Prop :=
  ∀ s m, height s ≤ 28 → height (wordStep m s) ≤ 28 → P s → P (wordStep m s)

theorem capped_preserves {P : WordState → Prop} (closed : ClosedBelow28 P)
    {s t : WordState} (path : Capped 28 s t) (hs : P s) : P t := by
  obtain ⟨ms, rfl, low⟩ := path
  induction ms generalizing s with
  | nil => exact hs
  | cons m ms ih =>
    obtain ⟨atStart, onTail⟩ := max_le_iff.mp low
    exact ih (closed s m atStart ((height_le_peak ms _).trans onTail) hs) onTail

/-- P が E₃ と両立しなければ、P を満たす着地点はどれも E₃ 側の入口にならない。 -/
theorem not_landing_of_filter {P : WordState → Prop} (closed : ClosedBelow28 P)
    (notEnd : ¬ P E3) {q : WordState} (hq : P q) : ¬ Landing q :=
  fun h => notEnd (capped_preserves closed ((landing_iff q).1 h).1 hq)

/-- 不達に十分な二つの検査。低い領域の閉性と、E₃ 側に入る前の高→低の一手で
P が回復すること。後者は別途示す必要がある。 -/
theorem no_route_of_return_filter {P : WordState → Prop} (closed : ClosedBelow28 P)
    (start : P S) (notEnd : ¬ P E3)
    (onReturn : ∀ pre m, BeforeEComponent pre S → 28 < height (wordRun pre S) →
      height (wordStep m (wordRun pre S)) ≤ 28 → P (wordStep m (wordRun pre S))) : ¬ Goal := by
  have separated28 := fun low => notEnd (capped_preserves closed low start)
  intro route
  obtain ⟨pre, m, before, entry⟩ := (goal_iff_first_entry separated28).1 route
  have lands := onReturn pre m before entry.1 (entry_lands_low entry)
  exact notEnd (capped_preserves closed entry.2 lands)

/-! ### 実語による足場
どちらの着地点でも第一語 f は同じ。外向き m4 で第二語に f を足し、
帰還 m5 で同じ9組が消える。E₃ 側の着地点からは m12 の一手で E₃ に戻る。
-/
def nearE3 : WordState := wordStep .m13 E3

theorem same_return_data (q : WordState) (h : q = nearE3 ∨ q = S) :
    q.1 = f ∧ f.length = 9 ∧ height q = 22 ∧ height (wordStep .m4 q) = 31 ∧
    (wordStep .m4 q).2 = q.2 ++ f ∧ wordStep .m5 (wordStep .m4 q) = q := by
  rcases h with rfl | rfl <;> decide +kernel

theorem nearE3_landing : Landing nearE3 := by
  refine ⟨wordStep .m4 nearE3, .m5, ?_, ?_, [.m12], ?_, ?_⟩ <;> decide +kernel

theorem S_not_landing (separated28 : ¬ Capped 28 S E3) : ¬ Landing S :=
  fun h => separated28 ((landing_iff S).1 h).1

theorem cyclic_core_lengths :
    (FreeGroup.reduceCyclically nearE3.2).length = 11 ∧
    (FreeGroup.reduceCyclically S.2).length = 13 := by decide +kernel

end AK3.E3ReturnQuestion
