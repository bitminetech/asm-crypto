import Proofs.BlsMillerLoop.ARMInvoke

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

def Site.trace (k : Site) (s : Arm64.State) : List Crypto.ARM64.Imported.InstructionObservation :=
  decodedEvents k.args s ++ [instructionObservation k.branch (runDecoded k.args s)]

theorem Site.limit (k : Site) (s : Arm64.State) : (k.trace s).length ≤ 5 := by
  cases k
  · exact (by decide : 3 ≤ 5)
  · exact (by decide : 4 ≤ 5)
  · exact (by decide : 5 ≤ 5)
  · exact (by decide : 4 ≤ 5)
  · exact (by decide : 4 ≤ 5)


theorem Site.public (k : Site) {s t : Arm64.State} (pc : s.pc = t.pc)
    (sp : s.sp = t.sp) :
    k.trace s = k.trace t := by
  cases s
  cases t
  simp only at pc sp
  subst_vars
  cases k <;> rfl

theorem Site.target (k : Site) (base : Word) (s : Arm64.State) :
    (k.child base s).pc = base + BitVec.ofInt 64 k.delta := rfl

theorem Site.resume_at {s t : Arm64.State} {base : Word} (k : Site)
    (p : Prepared s (runDecoded k.args s) (BitVec.ofNat 64 k.argBytes))
    (post : Returned (k.child base s) t) :
    Carried s t ∧ t.pc = base + BitVec.ofNat 64 (k.offset + 4) ∧
      t.sp = s.sp :=
  resume p post

#print axioms Site.limit
#print axioms Site.public
#print axioms Site.target
#print axioms Site.resume_at

end Crypto.BlsMillerLoop.ARM64
