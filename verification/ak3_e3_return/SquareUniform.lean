import SquareSearch

/-! 行列と置換の証明書に列挙した第一語について、任意の g を除外するカーネル検査。 -/
namespace AK3.E3ReturnQuestion.SquareUniform

open Verify AtomicSemantics MiddleQuotients SurvivingPivots

private structure Matrix where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

private def Matrix.act (m : Matrix) (p : Nat) (i : Fin (p+1)) : Fin (p+1) :=
  let num := if i.val = p then m.a else m.a * i.val + m.b
  let den := (if i.val = p then m.c else m.c * i.val + m.d) % p
  Fin.ofNat (p+1) (if den = 0 then p else (num * den^(p-2)) % p)

private def Matrix.adj (m : Matrix) (p : Nat) : Matrix := ⟨m.d,p - m.b % p,p - m.c % p,m.a⟩

-- 実際の二方向の合成を検査するので、入力表の素数性・行列式に関する仮定は不要。
private def permutation? (m : Matrix) (p : Nat) : Option (Equiv.Perm (Fin (p+1))) :=
  let act := m.act p
  let back := (m.adj p).act p
  if h : (∀ i, back (act i) = i) ∧ (∀ i, act (back i) = i) then
    some ⟨act,back,h.1,h.2⟩
  else none

-- CSV は elaboration 時に数値・文字のリストへ移す。以下の置換構成と判定はカーネルで行う。
private def letter? : Char → Option (Bool × Bool)
  | 'x' => some (true,true)
  | 'X' => some (true,false)
  | 'y' => some (false,true)
  | 'Y' => some (false,false)
  | _ => none

private abbrev Row := List Nat × List (List (Bool × Bool))

private def parseRow (line : String) : Option Row := do
  let fields := line.splitOn ","
  let [ws] := fields.drop 9 | none
  let numbers ← (fields.take 9).mapM String.toNat?
  let words ← (ws.splitOn " ").mapM fun s => s.toList.mapM letter?
  return (numbers,words)

elab "squareUniformRows%" : term => do
  let csv := include_str "square_uniform.csv"
  let lines := (csv.trimAscii.toString.splitOn "\n").drop 1
  let some rows := lines.mapM parseRow | throwError "Invalid square_uniform.csv"
  return Lean.toExpr rows

private structure Batch where
  size : Nat
  hom : F →* Equiv.Perm (Fin size)
  words : List Word

private def readBatch (row : Row) : Option Batch := do
  let [p,a,b,c,d,e,f,g,h] := row.1 | none
  let x ← permutation? ⟨a,b,c,d⟩ p
  let y ← permutation? ⟨e,f,g,h⟩ p
  let words : List Word := row.2.map fun w => w.map fun (isX,pos) => (if isX then 0 else 1,pos)
  return ⟨p+1,FreeGroup.lift (fun i => if i = 0 then x else y),words⟩

private def rows : List Row := squareUniformRows%
private def batches := rows.filterMap readBatch

/-- CSV の各行で指定した自由群の語を、同じ順序で結合したリスト。 -/
def words : List Word := batches.flatMap Batch.words

theorem list_spec : rows.length = 10 ∧ batches.length = rows.length ∧ words.length = 27 ∧
    words.Nodup ∧ (words.all fun w => w.length == 33) = true := by decide +kernel

private def checked (b : Batch) : Bool :=
  decide (∀ i : Fin b.size, (b.hom (pivot 4)^2) i = i) &&
  decide (∃ i : Fin b.size, (b.hom (x*y)^2) i ≠ i) &&
  b.words.all fun w => decide (∀ i : Fin b.size, b.hom (FreeGroup.mk w) i = i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked_all : batches.all checked = true := by decide +kernel

private theorem exclude_batch (b : Batch) (ok : checked b = true) {w : Word}
    (member : w ∈ b.words) (g : F) :
    ¬ Modulo ((g * FreeGroup.mk w * g⁻¹) * (pivot 4)^(-2 : ℤ)) (pivot 4) (x*y) := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨square,⟨i,moved⟩⟩,killed⟩ := ok
  have sq : b.hom (pivot 4)^2 = 1 := Equiv.ext square
  have neq : b.hom (x*y)^2 ≠ 1 := fun h => moved (DFunLike.congr_fun h i)
  exact SquareSearch.all_conjugators b.hom (Equiv.ext (killed w member)) sq
    (FirstConjugacy.separated_by_power sq neq) g

/-- 最初の27語の表に対する、長さ無制限の反証。 -/
theorem all_conjugators {w : Word} (hw : w ∈ words) (g : F) :
    ¬ Modulo ((g * FreeGroup.mk w * g⁻¹) * (pivot 4)^(-2 : ℤ)) (pivot 4) (x*y) := by
  obtain ⟨b,hb,member⟩ := List.mem_flatMap.mp hw
  exact exclude_batch b (List.all_eq_true.mp checked_all b hb) member g

-- 追加の有限体表現は射影直線上の置換を直接読み、逆置換を両方向で照合する。
-- 各点の像を1バイトずつ格納し、カーネルは i 番目の像をビットシフトで取り出す。
private abbrev Images := Nat × Nat
private abbrev PermRow := Nat × Images × Images × List (List (Bool × Bool))

private def pack (xs : List Nat) : Nat := xs.foldr (fun i tail => (tail <<< 8) + i) 0

private def images (xs : List Nat) : Images := (pack xs, pack ((List.range xs.length).map xs.idxOf))

private def parsePermRow (line : String) : Option PermRow := do
  let [xs,ys,ws] := line.splitOn "," | none
  let x ← (xs.splitOn " ").mapM String.toNat?
  let y ← (ys.splitOn " ").mapM String.toNat?
  let words ← (ws.splitOn " ").mapM fun s => s.toList.mapM letter?
  guard (0 < x.length && x.length ≤ 256 && x.length == y.length)
  guard (x.all (· < x.length) && y.all (· < y.length))
  return (x.length-1,images x,images y,words)

elab "squarePermRows%" : term => do
  let lines := ((include_str "square_extra_perms.csv").trimAscii.toString.splitOn "\n").drop 1
  let some rows := lines.mapM parsePermRow | throwError "Invalid square_extra_perms.csv"
  return Lean.toExpr rows

private def tablePerm? (table : Images) (n : Nat) : Option (Equiv.Perm (Fin (n+1))) := do
  let lookup (packed : Nat) (i : Fin (n+1)) := Fin.ofNat (n+1) ((packed >>> (8*i.val)) % 256)
  let act := lookup table.1
  let inv := lookup table.2
  if h : (∀ i, inv (act i) = i) ∧ (∀ i, act (inv i) = i) then
    return ⟨act,inv,h.1,h.2⟩
  else none

private def readPermBatch (row : PermRow) : Option Batch := do
  let (n,xt,yt,words) := row
  let x ← tablePerm? xt n
  let y ← tablePerm? yt n
  let ws : List Word := words.map fun w => w.map fun (isX,pos) => (if isX then 0 else 1,pos)
  return ⟨n+1,FreeGroup.lift (fun i => if i = 0 then x else y),ws⟩

private def extraBatches := (squarePermRows% : List PermRow).filterMap readPermBatch

/-- 170点の置換2組で追加した第一語。 -/
def extraWords : List Word := extraBatches.flatMap Batch.words

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem extended_spec : extraBatches.length = 2 ∧ (words ++ extraWords).length = 29 ∧
    (words ++ extraWords).Nodup ∧ (extraWords.all fun w => w.length == 33) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem extra_checked : extraBatches.all checked = true := by decide +kernel

theorem extended_all {w : Word} (hw : w ∈ words ++ extraWords) (g : F) :
    ¬ Modulo ((g * FreeGroup.mk w * g⁻¹) * (pivot 4)^(-2 : ℤ)) (pivot 4) (x*y) := by
  rcases List.mem_append.mp hw with h | h
  · exact all_conjugators h g
  · obtain ⟨b,hb,member⟩ := List.mem_flatMap.mp h
    exact exclude_batch b (List.all_eq_true.mp extra_checked b hb) member g

end AK3.E3ReturnQuestion.SquareUniform
