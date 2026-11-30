import NilpotentKernelLifts
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Nat.Log

/-! 整数行列への忠実な表現で、K の下部中心列が自由群の非自明語を分離することを示す。 -/
namespace AK3.E3ReturnQuestion.LowerCentralSeparation

open Verify AbelianKernelLifts
open scoped Matrix commutatorElement

private abbrev M := Matrix (Fin 2) (Fin 2) ℤ

private def upper : Mˣ where
  val := !![1, 4; 0, 1]
  inv := !![1, -4; 0, 1]
  val_inv := by decide +kernel
  inv_val := by decide +kernel

private def lower : Mˣ where
  val := !![1, 0; 4, 1]
  inv := !![1, 0; -4, 1]
  val_inv := by decide +kernel
  inv_val := by decide +kernel

private def gen (i : Fin 2) := if i = 0 then upper else lower
private def ρ : F →* Mˣ := FreeGroup.lift gen

/- 各行列を (1,1) に作用させる。簡約語の先頭の四文字は互いに異なる領域に送る。 -/
private abbrev Letter := Fin 2 × Bool
private def point (a : Mˣ) : ℤ × ℤ :=
  (a.val 0 0 + a.val 0 1, a.val 1 0 + a.val 1 1)

private def step (l : Letter) (p : ℤ × ℤ) : ℤ × ℤ :=
  let k : ℤ := if l.2 then 4 else -4
  if l.1 = 0 then (p.1+k*p.2,p.2) else (p.1,p.2+k*p.1)

private def zone (l : Letter) (p : ℤ × ℤ) : Prop :=
  let (a,b) := if l.1 = 0 then p else p.swap
  let a := if l.2 then a else -a
  (0 < b ∧ b < a) ∨ (a < b ∧ b < 0)

private theorem point_step (l : Letter) (v : Mˣ) :
    point ((cond l.2 (gen l.1) (gen l.1)⁻¹) * v) = step l (point v) := by
  obtain ⟨i,s⟩ := l
  fin_cases i <;> cases s <;> apply Prod.ext <;>
    simp [point,step,gen,upper,lower,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

private theorem zone_step (l b : Letter) (p : ℤ × ℤ) (red : l.1 = b.1 → l.2 = b.2)
    (h : zone b p) : zone l (step l p) := by
  obtain ⟨i,s⟩ := l
  obtain ⟨j,t⟩ := b
  obtain ⟨a,b⟩ := p
  fin_cases i <;> fin_cases j <;> cases s <;> cases t <;> simp_all [zone,step] <;> omega

private theorem point_cons (l : Letter) (w : List Letter) :
    point (ρ (FreeGroup.mk (l::w))) = step l (point (ρ (FreeGroup.mk w))) := by
  simp only [ρ,FreeGroup.lift_mk,List.map_cons,List.prod_cons]
  exact point_step l _

private theorem reduced_in_zone (l : Letter) (w : List Letter) (red : FreeGroup.IsReduced (l::w)) :
    zone l (point (ρ (FreeGroup.mk (l::w)))) := by
  rw [point_cons]
  induction w generalizing l with
  | nil =>
    obtain ⟨i,s⟩ := l
    fin_cases i <;> cases s <;> norm_num [ρ,FreeGroup.lift_mk,zone,point,step]
  | cons b w ih =>
    obtain ⟨adj,tail⟩ := FreeGroup.isReduced_cons_cons.mp red
    apply zone_step _ _ _ adj
    rw [point_cons]
    exact ih b tail

private theorem faithful_one {w : F} (hw : ρ w = 1) : w = 1 := by
  have rep : FreeGroup.mk w.toWord = w := FreeGroup.mk_toWord
  have red := FreeGroup.isReduced_toWord (x := w)
  cases e : w.toWord with
  | nil => rw [e] at rep; exact rep.symm
  | cons l rest =>
    rw [e] at red rep
    have h := reduced_in_zone l rest red
    rw [rep,hw] at h
    obtain ⟨i,s⟩ := l
    fin_cases i <;> cases s <;> norm_num [point,zone] at h

/-- 単位行列との差の全成分が t の倍数である可逆行列。 -/
private def congruence (t : ℤ) : Subgroup Mˣ where
  carrier := {g | ∃ A : M, g.val - 1 = t • A}
  one_mem' := ⟨0,by simp⟩
  mul_mem' := by
    rintro a b ⟨A,ha⟩ ⟨B,hb⟩
    refine ⟨A * b.val + B,?_⟩
    calc
      (a*b).val - 1 = (a.val-1)*b.val + (b.val-1) := by rw [Units.val_mul]; noncomm_ring
      _ = _ := by rw [ha,hb,smul_add,smul_mul_assoc]
  inv_mem' := by
    rintro a ⟨A,ha⟩
    refine ⟨-(A*(a⁻¹).val),?_⟩
    calc
      (a⁻¹).val - 1 = -((a.val-1)*(a⁻¹).val) := by simp [sub_mul]
      _ = _ := by rw [ha,smul_mul_assoc,smul_neg]

private theorem comm_congruence {m n : ℤ} {a b : Mˣ}
    (ha : a ∈ congruence m) (hb : b ∈ congruence n) : ⁅a,b⁆ ∈ congruence (m*n) := by
  obtain ⟨A,ha⟩ := ha
  obtain ⟨B,hb⟩ := hb
  have diff : a.val*b.val - b.val*a.val = (m*n) • (A*B-B*A) := by
    calc
      _ = (a.val-1)*(b.val-1) - (b.val-1)*(a.val-1) := by noncomm_ring
      _ = _ := by rw [ha,hb]; simp only [smul_mul_assoc,mul_smul_comm,smul_smul,smul_sub,mul_comm n m]
  refine ⟨(A*B-B*A)*(a⁻¹).val*(b⁻¹).val,?_⟩
  calc
    ⁅a,b⁆.val - 1 = (a.val*b.val - b.val*a.val)*(a⁻¹).val*(b⁻¹).val := by
      simp [commutatorElement_def,sub_mul,mul_assoc]
    _ = _ := by rw [diff,smul_mul_assoc,smul_mul_assoc]

private theorem image_even (w : F) : ρ w ∈ congruence 2 := by
  refine FreeGroup.induction_on (motive := fun a => ρ a ∈ congruence 2) w ?_ ?_ ?_ ?_
  · rw [map_one]; exact (congruence 2).one_mem
  · intro i
    change FreeGroup.lift gen (FreeGroup.of i) ∈ _
    rw [FreeGroup.lift_apply_of]
    fin_cases i
    · exact ⟨!![0,2;0,0],by decide +kernel⟩
    · exact ⟨!![0,0;2,0],by decide +kernel⟩
  · intro a ha; rw [map_inv]; exact (congruence 2).inv_mem ha
  · intro a b ha hb; rw [map_mul]; exact (congruence 2).mul_mem ha hb

private theorem image_stage (n : ℕ) : K.lowerCentralSeries n ≤ (congruence (2^(n+1))).comap ρ := by
  induction n with
  | zero => exact fun w _ => image_even w
  | succ n ih =>
    apply Subgroup.commutator_le.mpr
    intro a ha b _
    change ρ ⁅a,b⁆ ∈ congruence (2^(n+1+1))
    rw [map_commutatorElement,pow_succ]
    exact comm_congruence (ih ha) (image_even b)

private def entryDepth (w : F) (i j : Fin 2) : ℕ := (((ρ w).val-1) i j).natAbs.log2

/-- 行列と単位行列の成分差から、語 w を検査するのに十分な深さを計算する。 -/
def wordDepth (w : F) : ℕ :=
  Finset.univ.sup fun i : Fin 2 => Finset.univ.sup (entryDepth w i)

theorem eq_one_at_wordDepth {w : F} (mem : w ∈ K.lowerCentralSeries (wordDepth w)) : w = 1 := by
  apply faithful_one
  apply Units.ext
  apply sub_eq_zero.mp
  ext i j
  let d : ℤ := ((ρ w).val-1) i j
  change d = 0
  have le : d.natAbs.log2 ≤ wordDepth w :=
    (Finset.le_sup (f := entryDepth w i) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun k => Finset.univ.sup (entryDepth w k)) (Finset.mem_univ i))
  have stage := K.lowerCentralSeries_antitone le mem
  obtain ⟨A,hA⟩ := image_stage d.natAbs.log2 stage
  have divides : (2:ℤ)^(d.natAbs.log2+1) ∣ d :=
    ⟨A i j,congrFun (congrFun hA i) j⟩
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs divides
  simpa using (Nat.lt_log2_self (n := d.natAbs))

private theorem entry_size (w : List Letter) (i j : Fin 2) :
    |(ρ (FreeGroup.mk w)).val i j| ≤ (5:ℤ)^w.length := by
  induction w generalizing i j with
  | nil => fin_cases i <;> fin_cases j <;> norm_num [ρ,FreeGroup.lift_mk]
  | cons l w ih =>
    have h₀ := abs_le.mp (ih 0 j)
    have h₁ := abs_le.mp (ih 1 j)
    have factor : ρ (FreeGroup.mk (l::w)) =
        (cond l.2 (gen l.1) (gen l.1)⁻¹) * ρ (FreeGroup.mk w) := by simp [ρ,FreeGroup.lift_mk]
    rw [factor,abs_le,List.length_cons,pow_succ]
    obtain ⟨k,s⟩ := l
    fin_cases k <;> cases s <;> fin_cases i <;>
      simp [gen,upper,lower,Matrix.mul_apply,Fin.sum_univ_two] <;> omega

/-- 長さ k の語の各行列成分は絶対値が 5^k 以下。十分な照合深さを長さから求められる。 -/
theorem wordDepth_le_length (w : List (Fin 2 × Bool)) :
    wordDepth (FreeGroup.mk w) ≤ (5^w.length+1).log2 := by
  apply Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
  simp only [entryDepth,Nat.log2_eq_log_two]
  apply Nat.log_mono_right
  have val : ((ρ (FreeGroup.mk w)).val i j).natAbs ≤ 5^w.length := by
    rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs]
    exact_mod_cast entry_size w i j
  have unit : ((1:M) i j).natAbs ≤ 1 := by fin_cases i <;> fin_cases j <;> decide
  exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add val unit)

/-- 全ての段に残る語は単位元である。 -/
theorem separated {w : F} (all : ∀ n, w ∈ K.lowerCentralSeries n) : w = 1 :=
  eq_one_at_wordDepth (all _)

end AK3.E3ReturnQuestion.LowerCentralSeparation
