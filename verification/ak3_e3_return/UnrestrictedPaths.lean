import PrimitiveSlice

/-! AK の14操作による到達を、自由群の任意の語を頂点の成分とする有限鎖で表す。 -/
namespace AK3.E3ReturnQuestion.UnrestrictedPaths

open Verify AtomicSemantics Candidate.AK3AtomicInvariants Candidate.AK3TwoMix
open MiddleQuotients TwoSidedD

/-- (a,b) から (b,c) へ進む条件は、b を消した商で a と c が符号付き共役になること。 -/
inductive Link : GroupState → GroupState → Prop where
  | next {a b c : F} (h : Modulo b a c) : Link (a,b) (b,c)

abbrev Chain := Relation.ReflTransGen Link

private theorem flip (a b : F) : Link (a,b) (b,a) := .next (signed_refl _)

private theorem replace_first {a b c : F} (h : Modulo b a c) : Chain (a,b) (c,b) :=
  (Relation.ReflTransGen.single (.next h : Link (a,b) (b,c))).tail (flip b c)

private theorem replace_second {a b c : F} (h : Modulo a b c) : Chain (a,b) (a,c) :=
  (Relation.ReflTransGen.single (flip a b)).tail (.next h)

private theorem atomic (m : Move) (s : GroupState) : Chain s (groupStep m s) := by
  obtain ⟨a,b⟩ := s
  cases m
  all_goals first | apply replace_first | apply replace_second
  all_goals apply (zero_mix_iff ..).mp
  all_goals first
    | exact ⟨[.m1],rfl,rfl⟩
    | exact ⟨[.m4],rfl,rfl⟩
    | exact ⟨[.m5],rfl,rfl⟩
    | exact ⟨[.m10],rfl,rfl⟩
    | exact ⟨[.m11],rfl,rfl⟩
    | exact ⟨[.m12],rfl,rfl⟩
    | exact ⟨[.m13],rfl,rfl⟩

private theorem run_append (l r : List Move) (s : GroupState) :
    groupRun (l ++ r) s = groupRun r (groupRun l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons m l ih => exact ih _

/-- 各鎖から有限の実操作列が得られ、どの実操作列も鎖に移せる。 -/
theorem group_iff_chain (p q : GroupState) : (∃ ms, groupRun ms p = q) ↔ Chain p q := by
  constructor
  · rintro ⟨ms,rfl⟩
    induction ms generalizing p with
    | nil => exact .refl
    | cons m ms ih => exact (atomic m p).trans (ih _)
  · intro h
    induction h with
    | refl => exact ⟨[],rfl⟩
    | tail _ last ih =>
      obtain ⟨pre,hp⟩ := ih
      obtain ⟨hc⟩ := last
      obtain ⟨rest,_,hr⟩ := (zero_mix_iff ..).mpr hc
      have swapped (a b : F) : groupRun swapRows (a,b) = (b,a) := by
        simp [swapRows,groupRun,groupStep,mul_assoc]
      exact ⟨pre ++ (swapRows ++ rest),by rw [run_append,hp,run_append,swapped,hr]⟩

theorem reaches_iff_chain {p q : WordState} (hp : ReducedState p) (hq : ReducedState q) :
    Reaches p q ↔ Chain (evalState p) (evalState q) := by
  rw [← group_iff_chain]
  constructor
  · rintro ⟨ms,eq⟩
    exact ⟨ms,by rw [← eval_wordRun,eq]⟩
  · rintro ⟨ms,eq⟩
    refine ⟨ms,?_⟩
    rw [wordRun_canonical ms p hp,eq]
    exact Prod.ext (FreeGroup.toWord_mk.trans hq.1.reduce_eq) (FreeGroup.toWord_mk.trans hq.2.reduce_eq)

/-- 語形・高さ・右乗算の回数・E₃への入口を指定しない元の到達問題。 -/
theorem goal_iff_chain : Goal ↔ Chain (evalState S) (evalState E3) := by
  apply reaches_iff_chain <;> constructor <;> apply FreeGroup.IsReduced.of_reduce_eq <;> decide +kernel

/-- 閉条件の検査は、自由群の三つの語に対する一つの含意でよい。 -/
def Closed (P : GroupState → Prop) : Prop :=
  ∀ a b c : F, P (a,b) → Modulo b a c → P (b,c)

theorem Closed.preserves {P : GroupState → Prop} (closed : Closed P) {p q : GroupState}
    (h : Chain p q) (start : P p) : P q := by
  induction h with
  | refl => exact start
  | tail _ step ih => cases step with | next test => exact closed _ _ _ ih test

theorem not_goal_iff_separator :
    ¬ Goal ↔ ∃ P : GroupState → Prop, Closed P ∧ P (evalState S) ∧ ¬ P (evalState E3) := by
  rw [goal_iff_chain]
  constructor
  · intro sep
    exact ⟨Chain (evalState S),fun _ _ _ h step => h.tail (.next step),.refl,sep⟩
  · rintro ⟨P,closed,start,finish⟩ h
    exact finish (closed.preserves h start)

/-- a から c への商での照合に使う語 b が、固定した r の商で消える。 -/
def ThroughKernel (r a c : F) : Prop :=
  ∃ b : F, quotientMap r b = 1 ∧ Modulo b a c

/-- 正規閉包の中で照合に使う語を自由に替えても、何区間つないでも、
最初と最後の語の照合は r を使った一回にまとめられる。 -/
theorem through_kernel_iff (r a c : F) :
    Relation.ReflTransGen (ThroughKernel r) a c ↔ Modulo r a c := by
  constructor
  · intro h
    induction h with
    | refl => exact signed_refl _
    | tail _ step ih =>
      obtain ⟨b,kill,matchInQuotient⟩ := step
      exact signed_trans ih (PrimitiveSlice.relator_image (quotientMap r) kill matchInQuotient)
  · intro h
    exact .single ⟨r,quotientMap_relator r,h⟩

end AK3.E3ReturnQuestion.UnrestrictedPaths
