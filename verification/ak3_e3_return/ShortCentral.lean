import IntermediateBounds

/-! A finite cover of the 5,861 pairs remaining after the outer tests.
Each row kills the words in one list and separates the words in another
from b₄ by the number of fixed points of a common power. -/
namespace AK3.E3ReturnQuestion.ShortCentral

open Verify AtomicSemantics Candidate.AK3AtomicInvariants MiddleQuotients SurvivingPivots
open IntermediateBounds Candidate.AK3TwoMix

private abbrev ModelCode := Nat × Nat × Nat × Nat × Nat

-- A leading base-four digit 1 marks the end of each word of length ≤ 16.
-- Store one 33-bit slot per word so kernel evaluation can index the table
-- without unfolding a list of thousands of letter constructors.
private def parseWord (line : String) : Option (Bool × Nat × Nat) := do
  let [side,s] := line.splitOn "," | none
  guard (side == "u" || side == "v")
  let letters := s.toList
  guard (letters.length ≤ 16)
  let digits ← letters.mapM fun c => "xXyY".toList.idxOf? c
  let code := digits.foldr (fun d rest => 4*rest+d) 1
  let offsetDegree := 16 + letters.count 'x' - letters.count 'X'
  return (side == "u",code,offsetDegree)

elab "shortWords%" : term => do
  let lines := (include_str "short_intermediates.csv").trimAscii.toString.splitOn "\n"
  let some rs := (lines.drop 1).mapM parseWord | throwError "Invalid short_intermediates.csv"
  let pack (w : Nat) (xs : List Nat) := xs.foldr (fun x acc => (acc <<< w) + x) 0
  return Lean.toExpr (rs.length, pack 1 (rs.map fun r => r.1.toNat),
    pack 33 (rs.map fun r => r.2.1), pack 6 (rs.map fun r => r.2.2))

private def data : Nat × Nat × Nat × Nat := shortWords%

private def decode : Nat → Nat → Word
  | 0, _ => []
  | fuel+1, n => if n ≤ 1 then [] else
    (if n % 4 < 2 then 0 else 1, n % 2 == 0) :: decode fuel (n / 4)

def word (i : Nat) : Word := decode 16 ((data.2.2.1 >>> (33*i)) % 2^33)
private def degree (i : Nat) : Int := (((data.2.2.2 >>> (6*i)) % 64 : Nat) : Int) - 16
private def indices := List.range data.1
def first := indices.filter fun i => data.2.1.testBit i
def last := indices.filter fun i => !data.2.1.testBit i

private abbrev CoverCode := ModelCode × List Nat × List (Nat × Nat)

private def parseCover (models : Array ModelCode) (line : String) : Option CoverCode := do
  let [idx,k,d] := line.splitOn "," | none
  let m ← idx.toNat?
  let model ← models[m]?
  let killed ← (k.splitOn " ").mapM String.toNat?
  let apart ← (d.splitOn " ").mapM fun pair => do
    let [i,e] := pair.splitOn "/" | none
    return (← i.toNat?, ← e.toNat?)
  return (model,killed,apart)

elab "shortCover%" : term => do
  let lines (s : String) := s.trimAscii.toString.splitOn "\n"
  let some models := ((lines (include_str "intermediate_models.csv")).drop 1).mapM parseModel |
    throwError "Invalid intermediate_models.csv"
  let some rows := ((lines (include_str "short_cover.csv")).drop 1).mapM (parseCover models.toArray) |
    throwError "Invalid short_cover.csv"
  return Lean.toExpr rows

set_option maxRecDepth 100000 in
private def rows : List CoverCode := shortCover%

private def hom? (m : ModelCode) :
    Option (F →* Equiv.Perm (Fin (m.1+1))) := do
  let xx ← perm? m.1 m.2.1 m.2.2.1
  let yy ← perm? m.1 m.2.2.2.1 m.2.2.2.2
  return FreeGroup.lift fun i => if i = 0 then xx else yy

private def checks (r : CoverCode) : Bool :=
  match hom? r.1 with
  | none => false
  | some h =>
    (r.2.1.all fun i => decide (∀ a, h (FreeGroup.mk (word i)) a = a)) &&
    (r.2.2.all fun (j,e) =>
      decide (fixedCount (h (FreeGroup.mk (word j))^e) ≠ fixedCount (h (pivot 4)^e)))

private def hits (r : CoverCode) (i j : Nat) : Bool :=
  r.2.1.contains i && r.2.2.any (fun (t,_) => t == j)

private theorem hits_false {r : CoverCode} (ok : checks r = true) {i j : Nat}
    (hit : hits r i j = true) :
    ¬ Modulo (FreeGroup.mk (word i)) (pivot 4) (FreeGroup.mk (word j)) := by
  unfold checks at ok
  split at ok
  · contradiction
  rename_i h hh
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  simp only [hits,Bool.and_eq_true] at hit
  obtain ⟨ki, dj⟩ := hit
  obtain ⟨⟨t,e⟩,mem,eq⟩ := List.any_eq_true.mp dj
  change (t == j) = true at eq
  have htj : t = j := eq_of_beq eq
  subst t
  have kill : h (FreeGroup.mk (word i)) = 1 := Equiv.ext (ok.1 i (List.contains_iff_mem.mp ki))
  exact fun test => ok.2 (j,e) mem (fixed_sign e (signed_symm (PrimitiveSlice.relator_image h kill test)))

private def removeHits (rs : List CoverCode) (i : Nat) (js : List Nat) : List Nat :=
  rs.foldl (fun remaining r => remaining.filter fun j => !(hits r i j || hits r j i)) js

private theorem keep_witness {rs : List CoverCode} (ok : rs.all checks = true)
    {i j : Nat} {w : F} (hw : Witness w (FreeGroup.mk (word i)) (FreeGroup.mk (word j)))
    {js : List Nat} (mem : j ∈ js) : j ∈ removeHits rs i js := by
  induction rs generalizing js with
  | nil => exact mem
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨head,tail⟩ := ok
    apply ih tail
    apply List.mem_filter.mpr
    refine ⟨mem,?_⟩
    have a : hits r i j ≠ true := fun hit => hits_false head hit hw.2.1
    have b : hits r j i ≠ true := fun hit => hits_false head hit (signed_symm hw.2.2.1)
    simp [a,b]

def neighbors (i : Nat) : List Nat :=
  last.filter fun j => decide (degree j = degree i + 1 ∨ degree j = degree i - 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem counts : first.length = 64 ∧ last.length = 363 ∧
    (first.map (fun i => (neighbors i).length)).sum = 5861 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem coordinates : indices.all (fun i => decide
    (dx (FreeGroup.mk (word i)) = degree i ∧ dy (FreeGroup.mk (word i)) = 1)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem covered : first.all (fun i => (removeHits rows i (neighbors i)).isEmpty) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem certified : rows.all checks = true := by decide +kernel

theorem table_sizes : first.length = 64 ∧ last.length = 363 ∧
    (first.map (fun i => (neighbors i).length)).sum = 5861 := counts

/-- Covers every pairing of the two tables, for any starting word. Membership
of the outer survivors in these tables is checked separately by enumeration. -/
theorem excluded {i j : Nat} (hi : i ∈ first) (hj : j ∈ last) (w : F) :
    ¬ Witness w (FreeGroup.mk (word i)) (FreeGroup.mk (word j)) := by
  intro hw
  have coords (k : Nat) (hk : k ∈ indices) :
      dx (FreeGroup.mk (word k)) = degree k ∧ dy (FreeGroup.mk (word k)) = 1 :=
    of_decide_eq_true (List.all_eq_true.mp coordinates k hk)
  obtain ⟨xi,yi⟩ := coords i (List.mem_filter.mp hi).1
  obtain ⟨xj,yj⟩ := coords j (List.mem_filter.mp hj).1
  have adj := adjacent yi yj hw.2.1
  rw [xi,xj] at adj
  have mem : j ∈ neighbors i := List.mem_filter.mpr ⟨hj,decide_eq_true adj⟩
  have impossible := keep_witness certified hw mem
  have empty := List.all_eq_true.mp covered i hi
  exact List.not_mem_nil (List.isEmpty_iff.mp empty ▸ impossible)

/-- The outer enumeration need only supply a representative up to conjugacy
and inversion. This also covers nonminimal representatives of the same word. -/
def Represented (table : List Nat) (z : F) : Prop :=
  ∃ i ∈ table, SignedConj z (FreeGroup.mk (word i))

theorem excluded_classes {w u v : F} (hu : Represented first u) (hv : Represented last v) :
    ¬ Witness w u v := by
  obtain ⟨i,hi,ui⟩ := hu
  obtain ⟨j,hj,vj⟩ := hv
  exact fun h => excluded hi hj w ((witness_congr ui vj).mp h)

/-- The remaining input for the length bound is precisely coverage of each
outer test on words of length ≤ 16. The middle tests require no hypothesis. -/
theorem length_bound_of_outer_cover {w : F}
    (left : ∀ a : Word, a.length ≤ 16 → Modulo (pivot 4) w (FreeGroup.mk a) →
      Represented first (FreeGroup.mk a))
    (right : ∀ b : Word, b.length ≤ 16 → Modulo (pivot 4) (FreeGroup.mk b) r3 →
      Represented last (FreeGroup.mk b))
    {u v : F} (h : Witness w u v) (a b : Word)
    (hu : SignedConj u (FreeGroup.mk a)) (hv : SignedConj v (FreeGroup.mk b)) :
    17 ≤ a.length ∨ 17 ≤ b.length := by
  by_contra! small
  have h' := (witness_congr hu hv).mp h
  exact excluded_classes (left a (by omega) h'.1) (right b (by omega) h'.2.2.2) h'

end AK3.E3ReturnQuestion.ShortCentral
