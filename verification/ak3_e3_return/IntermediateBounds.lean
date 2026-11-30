import TerminalPowers
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! 三回帰還の中央二条件を指数和で絞る。最後の中間語が原始代表なら一方は整数の判定になる。 -/
namespace AK3.E3ReturnQuestion.IntermediateBounds

open Verify AtomicSemantics Candidate.AK3AtomicInvariants Candidate.AK3TwoMix
open MiddleQuotients SurvivingPivots
open scoped commutatorElement

def xDegree : F →* Multiplicative ℤ :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (if i = 0 then 1 else 0)

abbrev dx (z : F) : ℤ := (xDegree z).toAdd
abbrev dy (z : F) : ℤ := (TerminalPowers.yDegree z).toAdd

private def weight (a b : ℤ) : F →* Multiplicative ℤ where
  toFun z := Multiplicative.ofAdd (a*dx z + b*dy z)
  map_one' := by apply Multiplicative.toAdd.injective; simp [dx,dy]
  map_mul' z t := by apply Multiplicative.toAdd.injective; simp [dx,dy]; ring

private theorem weight_sign {r s t : F} {a b : ℤ} (killed : (weight a b) r = 1)
    (h : Modulo r s t) :
    a*dx t+b*dy t = a*dx s+b*dy s ∨ a*dx t+b*dy t = -(a*dx s+b*dy s) := by
  obtain ⟨g,e | e⟩ := PrimitiveSlice.relator_image (weight a b) killed h
  · left
    have eq := congrArg Multiplicative.toAdd e
    simpa [weight,mul_comm,add_comm] using eq
  · right
    have eq := congrArg Multiplicative.toAdd e
    simpa [weight,mul_comm,add_comm] using eq

private theorem degrees : dx (pivot 4) = 1 ∧ dy (pivot 4) = 0 ∧
    dx x = 1 ∧ dy x = 0 ∧ dx y = 0 ∧ dy y = 1 := by decide +kernel

/-- u を消した商で b と v が符号付き共役なら、二つの指数ベクトルの行列式が絞られる。 -/
theorem determinant {u v : F} (h : Modulo u (pivot 4) v) :
    dy u * dx v - dx u * dy v = dy u ∨ dy u * dx v - dx u * dy v = -dy u := by
  have kill : weight (dy u) (-dx u) u = 1 := by
    apply Multiplicative.toAdd.injective
    change dy u * dx u + -dx u * dy u = 0
    ring
  simpa only [degrees.1,degrees.2.1,mul_one,mul_zero,add_zero,neg_mul,← sub_eq_add_neg] using weight_sign kill h

/-- y 指数を両方とも +1 にそろえると、原始性によらず x 指数は隣り合う整数になる。 -/
theorem adjacent {u v : F} (hu : dy u = 1) (hv : dy v = 1) (h : Modulo u (pivot 4) v) :
    dx v = dx u + 1 ∨ dx v = dx u - 1 := by
  have e := determinant h
  rw [hu,hv] at e
  omega

private theorem collapse (n : ℤ) (g : F) :
    let q := quotientMap (x^n*y)
    q g = q x ^ (dx g - n*dy g) := by
  intro q
  have hy : q y = (q x ^ n)⁻¹ := by
    have h : q x ^ n * q y = 1 := by rw [← map_zpow,← map_mul]; exact quotientMap_relator _
    exact (inv_eq_of_mul_eq_one_right h).symm
  obtain ⟨_,_,xx,yx,xy,yy⟩ := degrees
  induction g using FreeGroup.induction_on with
  | one => simp [dx,dy]
  | of i =>
    fin_cases i
    · change q x = q x ^ (dx x - n*dy x)
      rw [xx,yx]; simp
    · change q y = q x ^ (dx y - n*dy y)
      rw [xy,yy,hy]; simp
  | inv_of i ih =>
    rw [map_inv,ih,← zpow_neg]
    congr 1
    simp [dx,dy]; ring
  | mul g h ihg ihh =>
    rw [map_mul,ihg,ihh,← zpow_add]
    congr 1
    simp [dx,dy]; ring

/-- 第三条件は x^n y を消した巡回群の完全な整数判定。 -/
theorem third_iff (n : ℤ) (u : F) :
    Modulo (x^n*y) u (pivot 4) ↔ dx u - n*dy u = 1 ∨ dx u - n*dy u = -1 := by
  constructor
  · intro test
    have kill : weight 1 (-n) (x^n*y) = 1 := by
      apply Multiplicative.toAdd.injective
      change 1 * dx (x^n*y) + -n * dy (x^n*y) = 0
      simp [dx,dy,map_zpow, xDegree,TerminalPowers.yDegree,x,y]
    have e := weight_sign kill (signed_symm test)
    simpa only [degrees.1,degrees.2.1,one_mul,mul_zero,add_zero,neg_mul,← sub_eq_add_neg] using e
  · intro h
    apply signed_symm
    rw [collapse n u,collapse n (pivot 4),degrees.1,degrees.2.1,mul_zero,sub_zero,zpow_one]
    rcases h with e | e
    · rw [e,zpow_one]; exact signed_refl _
    · rw [e,zpow_neg_one]; exact ⟨1,Or.inr (by simp)⟩

/-- 候補を反転・共役しても、それを消す商での検査は変わらない。 -/
theorem change_relator {r t : F} (hrt : SignedConj r t) (a b : F) :
    Modulo r a b ↔ Modulo t a b := by
  suffices step : ∀ {r t : F}, SignedConj r t → Modulo r a b → Modulo t a b from
    ⟨step hrt,step (signed_symm hrt)⟩
  intro r t h
  apply PrimitiveSlice.relator_image (quotientMap t)
  obtain ⟨g,e | e⟩ := Candidate.AK3Nonconjugacy.signedConj_map (quotientMap t) (signed_symm h)
  all_goals simpa only [quotientMap_relator,inv_one,mul_one,mul_inv_cancel] using e

def Witness (w u v : F) : Prop :=
  Modulo (pivot 4) w u ∧ Modulo u (pivot 4) v ∧ Modulo v u (pivot 4) ∧ Modulo (pivot 4) v r3

theorem exact_three_iff {w : Word} (red : FreeGroup.IsReduced w) :
    SecondMixQuestion.Exact 3 (w,E3.2) E3 ↔ ∃ u v, Witness (FreeGroup.mk w) u v := by
  have b : FreeGroup.mk E3.2 = pivot 4 := by decide +kernel
  have f₀ : FreeGroup.mk f = r3 := by decide +kernel
  simpa only [Witness,b,f₀] using SecondMixQuestion.three_iff w red

/-- u と v の符号付き共役類を独立に選び直せる。 -/
theorem witness_congr {w u u' v v' : F} (hu : SignedConj u u') (hv : SignedConj v v') :
    Witness w u v ↔ Witness w u' v' := by
  suffices step : ∀ {u u' v v' : F}, SignedConj u u' → SignedConj v v' →
      Witness w u v → Witness w u' v' from ⟨step hu hv,step (signed_symm hu) (signed_symm hv)⟩
  intro u u' v v' a b h
  obtain ⟨left,mid,right,last⟩ := h
  exact ⟨signed_trans left (Candidate.AK3Nonconjugacy.signedConj_map _ a),
    (change_relator a _ _).mp (signed_trans mid (Candidate.AK3Nonconjugacy.signedConj_map _ b)),
    (change_relator b _ _).mp (signed_trans (Candidate.AK3Nonconjugacy.signedConj_map _ (signed_symm a)) right),
    signed_trans (Candidate.AK3Nonconjugacy.signedConj_map _ (signed_symm b)) last⟩

/-- 原始代表の場合、第一・第二条件と正の2冪という条件だけで四条件を復元できる。 -/
theorem primitive_iff {w u : F} (same : w/r3 ∈ AbelianKernelLifts.D) (n : ℤ) :
    Witness w u (x^n*y) ↔ Modulo (pivot 4) w u ∧ Modulo u (pivot 4) (x^n*y) ∧
      ∃ k : ℕ, n = (2 : ℤ)^k := by
  constructor
  · rintro ⟨a,b,_,d⟩
    exact ⟨a,b,(TerminalPowers.terminal_iff n).mp d⟩
  · rintro ⟨a,b,d⟩
    refine ⟨a,b,(third_iff n u).mpr ?_,(TerminalPowers.terminal_iff n).mpr d⟩
    have e := determinant b
    have ex : dx (x^n*y) = n := by simp [dx,xDegree,x,y]
    have ey : dy (x^n*y) = 1 := by simp [dy,TerminalPowers.yDegree,x,y]
    rw [ex,ey,mul_one,mul_comm (dy u) n] at e
    rcases TerminalPowers.first_degree same a with h | h <;> change dy u = _ at h <;>
      rw [h] at e ⊢ <;> omega

/-- すべての長さの一共役補正に対し、原始末尾の候補となる b₄ の指数を制限する。 -/
theorem correction_exponents {w g : F} {m n : ℤ} (same : w/r3 ∈ AbelianKernelLifts.D)
    (h : Witness w ((g*w*g⁻¹)*(pivot 4)^m) (x^n*y)) :
    (∃ k : ℕ, n = (2 : ℤ)^k) ∧ (m = -n+1 ∨ m = -n-1) := by
  have kernel (d : F →* Multiplicative ℤ) : AbelianKernelLifts.D ≤ d.ker :=
    Subgroup.commutator_le.mpr fun a _ b _ => show d ⁅a,b⁆ = 1 by simp [commutatorElement_def]
  have eq (d : F →* Multiplicative ℤ) : d w = d r3 :=
    div_eq_one.mp (by rw [← map_div]; exact kernel d same)
  have fx : dx r3 = 0 := by decide +kernel
  have fy : dy r3 = -1 := by decide +kernel
  have xw : dx w = 0 := (congrArg Multiplicative.toAdd (eq xDegree)).trans fx
  have yw : dy w = -1 := (congrArg Multiplicative.toAdd (eq TerminalPowers.yDegree)).trans fy
  have coordinate (d : F →* Multiplicative ℤ) :
      (d ((g*w*g⁻¹)*(pivot 4)^m)).toAdd = (d w).toAdd + m*(d (pivot 4)).toAdd := by
    simp only [map_mul,map_inv,map_zpow,toAdd_mul,toAdd_inv,toAdd_zpow,zsmul_eq_mul,Int.cast_id]
    ring
  obtain ⟨a,b,c,e⟩ := h
  refine ⟨(TerminalPowers.terminal_iff n).mp e,?_⟩
  have bound := (third_iff n _).mp c
  have ex : dx ((g*w*g⁻¹)*(pivot 4)^m) = m := by
    rw [dx,coordinate]; change dx w + m*dx (pivot 4) = m; rw [xw,degrees.1]; ring
  have ey : dy ((g*w*g⁻¹)*(pivot 4)^m) = -1 := by
    rw [dy,coordinate]; change dy w + m*dy (pivot 4) = -1; rw [yw,degrees.2.1]; ring
  rw [ex,ey,mul_neg_one] at bound
  omega

/-- 以前の指数 −2 の枝では、原始末尾の指数は n=1 に確定する。 -/
theorem square_terminal {w g : F} {n : ℤ} (same : w/r3 ∈ AbelianKernelLifts.D)
    (h : Witness w ((g*w*g⁻¹)*(pivot 4)^(-2 : ℤ)) (x^n*y)) : n = 1 := by
  obtain ⟨⟨k,rfl⟩,bound⟩ := correction_exponents same h
  cases k with
  | zero => rfl
  | succ k => rw [pow_succ] at bound ⊢; omega

-- 位数が同じ置換も、べきの固定点数で区別できる。
def fixedCount {n : ℕ} (s : Equiv.Perm (Fin n)) : ℕ :=
  Fintype.card {i : Fin n // s i = i}

/-- 共役・反転は、任意のべきの固定点数を保つ。 -/
theorem fixed_sign {n : ℕ} {a b : Equiv.Perm (Fin n)} (e : ℕ) (h : SignedConj a b) :
    fixedCount (a^e) = fixedCount (b^e) := by
  change Fintype.card (Function.fixedPoints (a^e)) = Fintype.card (Function.fixedPoints (b^e))
  rw [Equiv.Perm.card_fixedPoints,Equiv.Perm.card_fixedPoints]
  obtain ⟨g,eq | eq⟩ := h <;> rw [eq,conj_pow] <;> simp

private abbrev DataRow := List (Bool × Bool) × Nat × Nat × Nat × Nat × Nat × Nat × Nat

private def pack (xs : List Nat) := xs.foldr (fun i tail => (tail <<< 8) + i) 0

/-- 置換と逆像の候補を8ビットずつ格納する。逆写像条件は `perm?` で検査する。 -/
def parseModel (line : String) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let [a,b] := line.splitOn "," | none
  let x ← (a.splitOn " ").mapM String.toNat?
  let y ← (b.splitOn " ").mapM String.toNat?
  guard (0 < x.length && x.length ≤ 256 && x.length == y.length)
  guard (x.all (· < x.length) && y.all (· < y.length))
  let indices := List.range x.length
  return (x.length-1,pack x,pack (indices.map x.idxOf),pack y,pack (indices.map y.idxOf))

private def parseCert (models : List (Nat × Nat × Nat × Nat × Nat)) (line : String) : Option DataRow := do
  let [s,n,i,e] := line.splitOn "," | none
  let w ← s.toList.mapM fun c => do
    guard ("xXyY".toList.contains c)
    return (c == 'x' || c == 'X', c == 'x' || c == 'y')
  let m ← i.toNat?
  let model ← models[m]?
  return (w,← n.toNat?,← e.toNat?,model)

elab "middlePrimitiveRows%" : term => do
  let lines (s : String) := (s.trimAscii.toString.splitOn "\n").drop 1
  let some ms := (lines (include_str "intermediate_models.csv")).mapM parseModel |
    throwError "Invalid intermediate_models.csv"
  let some rs := (lines (include_str "primitive_middle.csv")).mapM (parseCert ms) |
    throwError "Invalid primitive_middle.csv"
  return Lean.toExpr rs

/-- 両方向の合成を各点で検査して有限置換を作る。 -/
def perm? (n a b : Nat) : Option (Equiv.Perm (Fin (n+1))) :=
  let get (v : Nat) (i : Fin (n+1)) := Fin.ofNat (n+1) ((v >>> (8*i.val)) % 256)
  if h : (∀ i, get b (get a i) = i) ∧ (∀ i, get a (get b i) = i) then
    some ⟨get a,get b,h.1,h.2⟩
  else none

private structure Case where
  word : Word
  exponent : Nat
  power : Nat
  size : Nat
  hom : F →* Equiv.Perm (Fin size)

private def readCase (r : DataRow) : Option Case := do
  let (w,n,e,k,a,b,c,d) := r
  let xx ← perm? k a b
  let yy ← perm? k c d
  return ⟨w.map (fun (isX,pos) => (if isX then 0 else 1,pos)),n,e,k+1,
    FreeGroup.lift (fun i => if i = 0 then xx else yy)⟩

private def cases := (middlePrimitiveRows% : List DataRow).filterMap readCase
def primitiveCases : List (Word × ℕ) := cases.map fun c => (c.word,c.exponent)

private def checked (c : Case) : Bool :=
  decide (∀ i : Fin c.size, c.hom (FreeGroup.mk c.word) i = i) &&
    decide (fixedCount (c.hom (pivot 4)^c.power) ≠ fixedCount (c.hom (x^c.exponent*y)^c.power))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checks : primitiveCases.length = 54 ∧ primitiveCases.Nodup ∧ cases.all checked = true := by
  decide +kernel

theorem primitive_list_spec : primitiveCases.length = 54 ∧ primitiveCases.Nodup := ⟨checks.1,checks.2.1⟩

theorem primitive_exponent_counts :
    (primitiveCases.filter fun p => p.2 == 1).length = 17 ∧
    (primitiveCases.filter fun p => p.2 == 2).length = 36 ∧
    (primitiveCases.filter fun p => p.2 == 4).length = 1 := by decide +kernel

/-- 有限検査で残った54個の (u,n) それぞれで、第二条件が失敗する。 -/
theorem primitive_list_excluded {u : Word} {n : ℕ} (h : (u,n) ∈ primitiveCases) :
    ¬ Modulo (FreeGroup.mk u) (pivot 4) (x^n*y) := by
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have ok := List.all_eq_true.mp checks.2.2 c hc
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact fun test => ok.2 (fixed_sign c.power
    (PrimitiveSlice.relator_image c.hom (Equiv.ext ok.1) test))

private def spell (s : String) : F :=
  FreeGroup.mk (s.toList.map fun c => (if c == 'x' || c == 'X' then 0 else 1, c == 'x' || c == 'y'))

def shortFirst : F := spell "XYYXyyxxxy"
def start₁ : F := spell "xyyyyXYYxyyyyXYxYYYYXXyyyxxYYYYXY"
def start₂ : F := spell "XyyyxxYYYYXYxyyyyXYYxyyyyXYxYYYYX"

private def corrections : List (String × Bool) :=
  [("yyyyy",false),("yyxxyyyyXyX",true),("yyyy",true),("xyyyyXXYYxyyyy",false),("xyyyyXXyy",false)]

private def factor (c : String × Bool) : F :=
  spell c.1 * (if c.2 then pivot 4 else (pivot 4)⁻¹) * (spell c.1)⁻¹

/-- 長さ10の同じ中間語が二つの33文字の出発語に対する第一条件を実際に満たす。 -/
theorem short_first_attained : shortFirst.toWord.length = 10 ∧
    Modulo (pivot 4) start₁ shortFirst ∧ Modulo (pivot 4) start₂ shortFirst := by
  let q := quotientMap (pivot 4)
  let g := spell "xyyyyXyyx"
  have eq : start₁⁻¹ = (corrections.map factor).prod * (g*shortFirst*g⁻¹) := by decide +kernel
  have kills (c : String × Bool) : q (factor c) = 1 := by
    obtain ⟨s,sign⟩ := c
    cases sign <;> simp [factor,q,quotientMap_relator]
  have nils : q (corrections.map factor).prod = 1 := by
    rw [map_list_prod]
    apply List.prod_eq_one
    intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ht
    exact kills c
  have proj : (q start₁)⁻¹ = q g * q shortFirst * (q g)⁻¹ := by
    rw [← map_inv,eq,map_mul,nils,one_mul,map_mul,map_mul,map_inv]
  have first : Modulo (pivot 4) start₁ shortFirst :=
    ⟨(q g)⁻¹,Or.inr (by change q shortFirst = _; rw [proj]; group)⟩
  let h := spell "XyyyxxYYYYXY"
  have rotated : start₂ = h*start₁*h⁻¹ := by decide +kernel
  have sc : SignedConj start₁ start₂ := ⟨h,Or.inl rotated⟩
  exact ⟨by decide +kernel,first,signed_trans
    (Candidate.AK3Nonconjugacy.signedConj_map q (signed_symm sc)) first⟩

end AK3.E3ReturnQuestion.IntermediateBounds
