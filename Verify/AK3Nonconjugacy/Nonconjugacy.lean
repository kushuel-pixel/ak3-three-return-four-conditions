import Verify.AK3Nonconjugacy.BaumslagSolitar
import Verify.AK3Nonconjugacy.Length
import Verify.AK3Nonconjugacy.PowerGrowth

namespace Candidate.AK3Nonconjugacy
open HNNExtension Multiplicative Candidate.AK3AtomicInvariants

theorem five_not_mem_A : (ofAdd 5 : Base) ∉ A := by
  rintro ⟨g, hg⟩
  have h := congrArg toAdd hg
  change 3 * toAdd g = 5 at h
  omega

theorem neg_five_not_mem_B : (ofAdd (-5) : Base) ∉ B := by
  rintro ⟨g, hg⟩
  have h := congrArg toAdd hg
  change 4 * toAdd g = -5 at h
  omega

def block : List (ℤˣ × Base) := [(-1, ofAdd 0), (-1, ofAdd (-5)), (1, ofAdd 5)]
def blocks : ℕ → List (ℤˣ × Base)
  | 0 => []
  | n+1 => block ++ blocks n

def Adjacent (a b : ℤˣ × Base) : Prop :=
  a.2 ∈ toSubgroup A B a.1 → a.1 = b.1

theorem block_chain : block.IsChain Adjacent := by
  refine List.isChain_cons_cons.mpr ⟨?_, List.isChain_cons_cons.mpr ⟨?_, List.IsChain.singleton _⟩⟩
  · intro _; rfl
  · intro hm
    exact (neg_five_not_mem_B hm).elim

theorem blocks_chain (n : ℕ) : (blocks n).IsChain Adjacent := by
  induction n with
  | zero => exact List.isChain_nil
  | succ n ih =>
    refine List.isChain_append.mpr ⟨block_chain, ih, ?_⟩
    intro a ha b hb
    have ha' : a = (1, ofAdd 5) := by simpa [block, eq_comm] using ha
    subst a
    cases n with
    | zero => simp [blocks] at hb
    | succ n =>
      have hb' : b = (-1, ofAdd 0) := by simpa [blocks, block, eq_comm] using hb
      subst b
      intro hm
      exact (five_not_mem_A hm).elim

theorem blocks_length (n : ℕ) : (blocks n).length = 3*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [blocks, block, ih]; omega

noncomputable def bReduced (n : ℕ) : NormalWord.ReducedWord Base A B where
  head := 1
  toList := blocks n
  chain := blocks_chain n

theorem block_prod :
    (block.map (fun v => (HNNExtension.t : H) ^ (v.1:ℤ) * HNNExtension.of v.2)).prod = image b5 := by
  rw [image_b5]
  simp [block, t, base, mul_assoc]

theorem blocks_prod (n : ℕ) :
    ((blocks n).map (fun v => (HNNExtension.t : H) ^ (v.1:ℤ) * HNNExtension.of v.2)).prod = image b5 ^ n := by
  induction n with
  | zero => simp [blocks]
  | succ n ih => rw [blocks, List.map_append, List.prod_append, block_prod, ih, pow_succ']

theorem bReduced_prod (n : ℕ) : (bReduced n).prod phi = image b5 ^ n := by
  simpa [bReduced, NormalWord.ReducedWord.prod] using blocks_prod n

noncomputable def transversal : NormalWord.TransversalPair Base A B := Classical.choice inferInstance
noncomputable def L : H → ℕ := hnnLength phi transversal

@[simp] theorem L_one : L 1 = 0 := hnnLength_one phi transversal

theorem b5_power_length (n : ℕ) : L (image b5 ^ n) = 3*n := by
  have h := hnnLength_reduced phi transversal (bReduced n)
  rw [bReduced_prod] at h
  simpa [L, bReduced, blocks_length] using h

theorem ak_left_bounds (k : ℤ) (z : H) :
    L (image (ak k) * z) ≤ 1 + L z ∧ L ((image (ak k))⁻¹ * z) ≤ 1 + L z := by
  constructor
  · have h := hnnLength_tpow_mul phi transversal (-1) (base (-k) * z)
    simpa [image_ak, L, t, base, ← map_inv, mul_assoc, hnnLength_of_mul] using h
  · have h := hnnLength_tpow_mul phi transversal 1 z
    simpa [image_ak, L, t, base, mul_inv_rev, ← map_inv, mul_assoc, hnnLength_of_mul] using h

theorem hnn_not_signedConj (k : ℤ) : ¬ SignedConj (image b5) (image (ak k)) :=
  not_signedConj_of_power_growth L (image (ak k)) (image b5) L_one
    (hnnLength_left_bound phi transversal) (ak_left_bounds k) b5_power_length

end Candidate.AK3Nonconjugacy
