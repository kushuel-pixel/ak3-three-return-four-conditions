import Verify.AK3AtomicInvariants

namespace Candidate.AK3TwoMix
open Verify Verify.AtomicSemantics Candidate.AK3AtomicInvariants

universe u
variable {H : Type u} [Group H]

def stepH (a b : H) : Move → H × H → H × H
  | .m0, (r,s) => (r⁻¹,s)
  | .m1, (r,s) => (r,s⁻¹)
  | .m2, (r,s) => (r*s,s)
  | .m3, (r,s) => (r*s⁻¹,s)
  | .m4, (r,s) => (r,s*r)
  | .m5, (r,s) => (r,s*r⁻¹)
  | .m6, (r,s) => (a*r*a⁻¹,s)
  | .m7, (r,s) => (a⁻¹*r*a,s)
  | .m8, (r,s) => (b*r*b⁻¹,s)
  | .m9, (r,s) => (b⁻¹*r*b,s)
  | .m10, (r,s) => (r,a*s*a⁻¹)
  | .m11, (r,s) => (r,a⁻¹*s*a)
  | .m12, (r,s) => (r,b*s*b⁻¹)
  | .m13, (r,s) => (r,b⁻¹*s*b)

def runH (a b : H) : List Move → H × H → H × H
  | [], s => s
  | m::ms, s => runH a b ms (stepH a b m s)

theorem runH_append (a b : H) (xs ys : List Move) (s : H × H) :
    runH a b (xs++ys) s = runH a b ys (runH a b xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons m ms ih => simpa only [List.cons_append, runH] using ih (stepH a b m s)

theorem stepH_one (a b : H) (m : Move) : stepH a b m (1,1)=(1,1) := by
  cases m <;> simp [stepH]

theorem runH_one (a b : H) (ms : List Move) : runH a b ms (1,1)=(1,1) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simpa only [runH,stepH_one] using ih

theorem map_groupStep (f : F →* H) (m : Move) (r s : F) :
    (f (groupStep m (r,s)).1, f (groupStep m (r,s)).2) =
      stepH (f x) (f y) m (f r, f s) := by
  cases m <;> simp [groupStep, stepH, X, Y]

theorem map_groupRun (f : F →* H) (ms : List Move) (r s : F) :
    (f (groupRun ms (r,s)).1, f (groupRun ms (r,s)).2) =
      runH (f x) (f y) ms (f r, f s) := by
  induction ms generalizing r s with
  | nil => rfl
  | cons m ms ih =>
    simpa only [groupRun, runH, map_groupStep] using
      ih (groupStep m (r,s)).1 (groupStep m (r,s)).2

end Candidate.AK3TwoMix
