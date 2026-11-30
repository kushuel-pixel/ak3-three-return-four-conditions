import LowerCentralSeparation

/-! 深さごとに選べる有限操作列と、自由群で一本の列が届く条件を結ぶ。 -/
namespace AK3.E3ReturnQuestion.UniformRouteQuestion

open Verify AtomicSemantics AbelianKernelLifts NilpotentKernelLifts

/-- 元の操作列を自由群で実行し、終点の両成分を同じ深さで照合する。 -/
def Matches (n : ℕ) (ms : List Move) : Prop :=
  let t := evalState (wordRun ms S)
  t.1 / (evalState E3).1 ∈ K.lowerCentralSeries n ∧
    t.2 / (evalState E3).2 ∈ K.lowerCentralSeries n

theorem every_stage (n : ℕ) : ∃ ms, Matches n ms := endpoint_lower_central n

private theorem weaken {m n : ℕ} {ms : List Move} (le : m ≤ n) (h : Matches n ms) :
    Matches m ms :=
  ⟨K.lowerCentralSeries_antitone le h.1,K.lowerCentralSeries_antitone le h.2⟩

/-- 固定した一本の列について、全段での一致は自由簡約した語対の一致と同値。 -/
theorem fixed_route_iff (ms : List Move) : (∀ n, Matches n ms) ↔ wordRun ms S = E3 := by
  constructor
  · intro all
    have pair : evalState (wordRun ms S) = evalState E3 := Prod.ext
      (div_eq_one.mp (LowerCentralSeparation.separated (fun n => (all n).1)))
      (div_eq_one.mp (LowerCentralSeparation.separated (fun n => (all n).2)))
    have start : ReducedState S := by constructor <;> apply FreeGroup.IsReduced.of_reduce_eq <;> decide +kernel
    have finish : ReducedState E3 := by constructor <;> apply FreeGroup.IsReduced.of_reduce_eq <;> decide +kernel
    rw [wordRun_canonical ms S start,← eval_wordRun,pair]
    exact Prod.ext (FreeGroup.toWord_mk.trans finish.1.reduce_eq)
      (FreeGroup.toWord_mk.trans finish.2.reduce_eq)
  · intro exactRoute n
    simp [Matches,exactRoute]

private instance : Fintype Move where
  elems := {.m0,.m1,.m2,.m3,.m4,.m5,.m6,.m7,.m8,.m9,.m10,.m11,.m12,.m13}
  complete m := by cases m <;> decide

/-- 語対の両成分と E₃ の差をそれぞれ検出できる深さ。 -/
private def pairDepth (s : WordState) : ℕ :=
  let t := evalState s
  max (LowerCentralSeparation.wordDepth (t.1 / (evalState E3).1))
    (LowerCentralSeparation.wordDepth (t.2 / (evalState E3).2))

/-- s から L 手以内の全ての終点を検査するのに十分な深さ。14 分岐を再帰的に列挙する。 -/
def testDepth : ℕ → WordState → ℕ
  | 0, s => pairDepth s
  | L+1, s => max (pairDepth s) (Finset.univ.sup fun m : Move => testDepth L (wordStep m s))

private theorem covers {L : ℕ} (ms : List Move) (short : ms.length ≤ L) (s : WordState) :
    pairDepth (wordRun ms s) ≤ testDepth L s := by
  induction L generalizing ms s with
  | zero =>
    have eq : ms = [] := List.length_eq_zero_iff.mp (by omega)
    subst ms
    exact le_rfl
  | succ L ih =>
    cases ms with
    | nil => exact le_max_left ..
    | cons m ms =>
      have rest : ms.length ≤ L := by simpa using short
      have le := Finset.le_sup (f := fun b => testDepth L (wordStep b s)) (Finset.mem_univ m)
      exact ((ih ms rest (wordStep m s)).trans le).trans (le_max_right ..)

private theorem exact_of_depth {ms : List Move} {n : ℕ}
    (le : pairDepth (wordRun ms S) ≤ n) (h : Matches n ms) : wordRun ms S = E3 := by
  have small := weaken le h
  have left := LowerCentralSeparation.eq_one_at_wordDepth (K.lowerCentralSeries_antitone
    (le_max_left ..) small.1)
  have right := LowerCentralSeparation.eq_one_at_wordDepth (K.lowerCentralSeries_antitone
    (le_max_right ..) small.2)
  apply (fixed_route_iff ms).mp
  intro k
  exact ⟨left ▸ (K.lowerCentralSeries k).one_mem,right ▸ (K.lowerCentralSeries k).one_mem⟩

/-- L 手以内の指定した列は、この一段の照合だけで自由群における成否が決まる。 -/
theorem testDepth_iff {L : ℕ} {ms : List Move} (short : ms.length ≤ L) :
    Matches (testDepth L S) ms ↔ wordRun ms S = E3 :=
  ⟨exact_of_depth (covers ms short S), fun eq => (fixed_route_iff ms).mpr eq _⟩

/-- L 手以下で全ての深さを通せれば、その L 手以内に自由群の経路がある。 -/
theorem exact_within_iff (L : ℕ) :
    (∃ ms : List Move, ms.length ≤ L ∧ wordRun ms S = E3) ↔
      ∀ n, ∃ ms : List Move, ms.length ≤ L ∧ Matches n ms := by
  constructor
  · rintro ⟨ms,short,eq⟩ n
    exact ⟨ms,short,(fixed_route_iff ms).mpr eq n⟩
  · intro all
    obtain ⟨ms,short,h⟩ := all (testDepth L S)
    exact ⟨ms,short,(testDepth_iff short).mp h⟩

private theorem cost_exists (n : ℕ) : ∃ d : ℕ, ∃ ms : List Move, ms.length = d ∧ Matches n ms := by
  obtain ⟨ms,ok⟩ := every_stage n
  exact ⟨ms.length,ms,rfl,ok⟩

/-- 深さ n において両成分が同時に一致する最小手数。 -/
noncomputable def minMoves (n : ℕ) : ℕ := by
  classical exact Nat.find (cost_exists n)

theorem minMoves_le_iff (n L : ℕ) :
    minMoves n ≤ L ↔ ∃ ms : List Move, ms.length ≤ L ∧ Matches n ms := by
  classical
  constructor
  · intro le
    obtain ⟨ms,eq,ok⟩ := Nat.find_spec (cost_exists n)
    exact ⟨ms,eq ▸ le,ok⟩
  · rintro ⟨ms,short,ok⟩
    exact (Nat.find_min' (cost_exists n) ⟨ms,rfl,ok⟩).trans short

theorem minMoves_monotone : Monotone minMoves := by
  intro m n le
  obtain ⟨ms,short,ok⟩ := (minMoves_le_iff n _).mp le_rfl
  exact (minMoves_le_iff m _).mpr ⟨ms,short,weaken le ok⟩

/-- 成立条件。深さによらない最小手数の一様上界が存在する。 -/
theorem goal_iff_bounded : Goal ↔ ∃ L, ∀ n, minMoves n ≤ L := by
  constructor
  · rintro ⟨ms,eq⟩
    exact ⟨ms.length,fun n => (minMoves_le_iff ..).mpr ⟨ms,le_rfl,(fixed_route_iff ms).mpr eq n⟩⟩
  · rintro ⟨L,bound⟩
    obtain ⟨ms,_,eq⟩ := (exact_within_iff L).mpr fun n => (minMoves_le_iff ..).mp (bound n)
    exact ⟨ms,eq⟩

/-- 不成立条件。どの手数上限に対しても、それを超えないと通れない深さが存在する。 -/
theorem not_goal_iff_escape : ¬ Goal ↔ ∀ L, ∃ n, L < minMoves n := by
  rw [goal_iff_bounded]
  push Not
  rfl

/-- 終点の高さ H と、E₃ の長い方の成分の長さ 11 から計算する深さ。 -/
def heightDepth (H : ℕ) : ℕ := (5^(H+11)+1).log2

private theorem depth_of_component (a b : Word) (H : ℕ) (ha : a.length ≤ H) (hb : b.length ≤ 11) :
    LowerCentralSeparation.wordDepth (FreeGroup.mk a / FreeGroup.mk b) ≤ heightDepth H := by
  rw [div_eq_mul_inv,FreeGroup.inv_mk,FreeGroup.mul_mk]
  apply (LowerCentralSeparation.wordDepth_le_length _).trans
  simp only [heightDepth,Nat.log2_eq_log_two]
  apply Nat.log_mono_right
  apply Nat.add_le_add_right
  apply Nat.pow_le_pow_right (by decide)
  simpa [FreeGroup.invRev] using Nat.add_le_add ha hb

/-- 終点の高さだけを指定すれば、途中の操作数・高さによらず一段の照合で足りる。 -/
theorem heightDepth_iff {ms : List Move} {H : ℕ} (short : height (wordRun ms S) ≤ H) :
    Matches (heightDepth H) ms ↔ wordRun ms S = E3 := by
  let s := wordRun ms S
  have sum : s.1.length + s.2.length ≤ H := short
  have cover : pairDepth s ≤ heightDepth H := max_le
    (depth_of_component _ _ H (by omega : s.1.length ≤ H) (by decide : E3.1.length ≤ 11))
    (depth_of_component _ _ H (by omega : s.2.length ≤ H) (by decide : E3.2.length ≤ 11))
  exact ⟨exact_of_depth cover,fun eq => (fixed_route_iff ms).mpr eq _⟩

/-- 目的を一つの深さと終点高さ20の条件に帰着する。Lean の深さ71は通常の γ₇₂。 -/
theorem goal_iff_height20 : Goal ↔
    ∃ ms : List Move, height (wordRun ms S) ≤ 20 ∧ Matches 71 ms := by
  have stage : heightDepth 20 = 71 := by decide
  constructor
  · rintro ⟨ms,eq⟩
    exact ⟨ms,by rw [eq]; decide,(fixed_route_iff ms).mpr eq _⟩
  · rintro ⟨ms,short,ok⟩
    exact ⟨ms,(heightDepth_iff short).mp (stage ▸ ok)⟩

/-- 同じ段で一致する列は存在する。終点高さが常に21以上なら、ちょうど不達。 -/
theorem not_goal_iff_height20 : ¬ Goal ↔
    ∀ ms : List Move, Matches 71 ms → 20 < height (wordRun ms S) := by
  rw [goal_iff_height20]
  constructor
  · intro noRoute ms ok
    by_contra! low
    exact noRoute ⟨ms,low,ok⟩
  · rintro high ⟨ms,low,ok⟩
    exact (Nat.not_lt.mpr low) (high ms ok)

/-- 手数も途中の高さも自由。全段で終点の高さだけを一様に抑えられるか。 -/
def BoundedEndHeight : Prop :=
  ∃ H : ℕ, ∀ n, ∃ ms : List Move, height (wordRun ms S) ≤ H ∧ Matches n ms

theorem goal_iff_bounded_end_height : Goal ↔ BoundedEndHeight := by
  constructor
  · rintro ⟨ms,eq⟩
    exact ⟨height E3,fun n => ⟨ms,by rw [eq],(fixed_route_iff ms).mpr eq n⟩⟩
  · rintro ⟨H,all⟩
    obtain ⟨ms,short,ok⟩ := all (heightDepth H)
    exact ⟨ms,(heightDepth_iff short).mp ok⟩

theorem not_goal_iff_end_height_escape : ¬ Goal ↔
    ∀ H : ℕ, ∃ n, ∀ ms : List Move, Matches n ms → H < height (wordRun ms S) := by
  rw [goal_iff_bounded_end_height]
  simp only [BoundedEndHeight, not_exists, not_forall, not_and]
  exact forall_congr' fun H => exists_congr fun n => forall_congr' fun ms => by
    by_cases fits : Matches n ms <;> simp_all

end AK3.E3ReturnQuestion.UniformRouteQuestion
