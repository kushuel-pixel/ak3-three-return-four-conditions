import TerminalPowers

/-! 高さ44の全72語について、三回帰還の最初の中間語を x^n y にできない。 -/
namespace AK3.E3ReturnQuestion.FirstPrimitive

open Verify AtomicSemantics Candidate.AK3AtomicInvariants Candidate.AK3TwoMix
open MiddleQuotients SurvivingPivots

private structure Detector where
  size : ℕ
  period : ℕ
  hom : F →* Equiv.Perm (Fin size)

private def detector {k : ℕ} (d : ℕ) (a b : Equiv.Perm (Fin k)) : Detector :=
  ⟨k,d,FreeGroup.lift (fun i => if i = 0 then a else b)⟩

private def models : List Detector := [
  detector 5 ([16,0,12,4,8] : List (Fin 17)).formPerm (List.map (Fin.ofNat 17) (List.range 16)).formPerm,
  detector 3 (([0,5,2] : List (Fin 8)).formPerm * [1,4,6].formPerm) (Equiv.addRight 1),
  detector 3 (([0,1,2] : List (Fin 8)).formPerm * [4,6,5].formPerm) (Equiv.addRight 1),
  detector 3 ([0,1,2] : List (Fin 9)).formPerm [1,3,5,7,2,4,6,8].formPerm]

private abbrev Row := Nat × Nat × List (Bool × Bool) × Nat

private def parseRow (line : String) : Option Row := do
  let [m,e,w,img] := line.splitOn "," | none
  let letters ← w.toList.mapM fun c => do
    guard ("xXyY".toList.contains c)
    return (c == 'x' || c == 'X', c == 'x' || c == 'y')
  return (← m.toNat?, ← e.toNat?,letters,← img.toNat?)

elab "firstPrimitiveRows%" : term => do
  let lines := ((include_str "first_primitive.csv").trimAscii.toString.splitOn "\n").drop 1
  let some rows := lines.mapM parseRow | throwError "Invalid first_primitive.csv"
  return Lean.toExpr rows

private def rows : List Row := firstPrimitiveRows%
private def word (row : Row) : Word :=
  row.2.2.1.map fun (isX,pos) => (if isX then 0 else 1,pos)

def words : List Word := rows.map word

theorem list_spec : words.length = 72 ∧ words.Nodup ∧ (words.all fun w => w.length == 33) = true := by
  decide +kernel

private def conditions (m : Detector) : Prop :=
  0 < m.period ∧ (∀ i, m.hom (pivot 4) i = i) ∧ ∀ i, (m.hom x ^ m.period) i = i

private instance (m : Detector) : Decidable (conditions m) := by unfold conditions; infer_instance

private def act (row : Row) {k : ℕ} (i : Fin k) : Fin k :=
  ⟨((row.2.2.2 >>> (8*i.val)) % 256) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def certifies (m : Detector) (row : Row) : Prop :=
  (∀ i : Fin m.size, m.hom (FreeGroup.mk (word row)) i = act row i) ∧
  (∀ i : Fin m.size, (act row)^[row.2.1] i = i) ∧
  ∀ j : Fin m.period, ∃ i : Fin m.size, ((m.hom x ^ j.val * m.hom y) ^ row.2.1) i ≠ i

private instance (m : Detector) (row : Row) : Decidable (certifies m row) := by
  unfold certifies
  infer_instance

private def checked (row : Row) : Bool :=
  match models[row.1-1]? with
  | none => false
  | some m => decide (certifies m row)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem certificates : models.all (fun m => decide (conditions m)) = true ∧
    rows.all checked = true := by decide +kernel

private theorem exclude_row (row : Row) (hr : row ∈ rows) (n : ℤ) :
    ¬ Modulo (pivot 4) (FreeGroup.mk (word row)) (x^n*y) := by
  have h := List.all_eq_true.mp certificates.2 row hr
  unfold checked at h
  split at h
  · contradiction
  rename_i m hm
  obtain ⟨pos,kill,period⟩ := List.all_eq_true.mp certificates.1 m (List.mem_of_getElem? hm) |> of_decide_eq_true
  obtain ⟨image,power,moved⟩ := of_decide_eq_true h
  have ker : m.hom (pivot 4) = 1 := Equiv.ext kill
  have zero : m.hom (FreeGroup.mk (word row)) ^ row.2.1 = 1 := by
    have eq : ⇑(m.hom (FreeGroup.mk (word row))) = act row := funext image
    apply Equiv.ext
    intro i
    simpa only [Equiv.Perm.coe_pow,Equiv.Perm.one_apply,eq] using power i
  let j : Fin m.period := ⟨(n % m.period).toNat, by
    have := Int.emod_lt_of_pos n (show (0:ℤ) < m.period by exact_mod_cast pos)
    omega⟩
  have modEq : (m.hom x)^n = (m.hom x)^j.val := by
    rw [zpow_eq_zpow_emod' n (Equiv.ext period : m.hom x ^ m.period = 1)]
    have e : (j.val : ℤ) = n % m.period := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    rw [← e,zpow_natCast]
  obtain ⟨i,miss⟩ := moved j
  have nz : (m.hom (x^n*y))^row.2.1 ≠ 1 := by
    rw [map_mul,map_zpow,modEq]
    exact fun eq => miss (DFunLike.congr_fun eq i)
  exact fun test => FirstConjugacy.separated_by_power zero nz (PrimitiveSlice.relator_image m.hom ker test)

/-- n を全整数で動かしても、72語のどれも b₄ を消した商で x^n y と符号付き共役にならない。 -/
theorem all_exponents {w : Word} (hw : w ∈ words) (n : ℤ) :
    ¬ Modulo (pivot 4) (FreeGroup.mk w) (x^n*y) := by
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hw
  exact exclude_row row hr n

theorem signed_first {w : Word} (hw : w ∈ words) {u : F} {n : ℤ}
    (hu : SignedConj u (x^n*y)) : ¬ Modulo (pivot 4) (FreeGroup.mk w) u :=
  fun h => all_exponents hw n (signed_trans h (Candidate.AK3Nonconjugacy.signedConj_map _ hu))

end AK3.E3ReturnQuestion.FirstPrimitive
