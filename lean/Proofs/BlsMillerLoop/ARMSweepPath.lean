import Proofs.BlsMillerLoop.ARMSweep

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)

theorem Sweep.replay (phase : Sweep) {base : Word} {s : Arm64.State} (live : s.status = .Running)
    (loaded : (program base).CodeLoaded s.mem) (pc : s.pc = base + BitVec.ofNat 64 phase.bumpAt) :
    Path base s (phase.events s) (phase.advance s) := by
  obtain ⟨first,branch,fits⟩ := phase.checks
  let t := runDecoded bump s
  obtain ⟨_,_,_,pos,_,_,ok⟩ := bumped s
  have next : t.pc = base + BitVec.ofNat 64 phase.branchAt := by
    unfold t
    rw [pos,pc,BitVec.add_assoc,phase.positions.1]
  have front := fragment_exact loaded first pc (ok.trans live)
  have after : (execute phase.jump t).status = .Running := by
    simp only [Sweep.jump,execute,Arm64.execInstWithSvc,Arm64.State.setPC,Arm64.State.advancePC]
    split <;> exact ok.trans live
  have back := wrapper_step next fits (ok.trans live) (front.keeps_code loaded) branch
    (.localStep (by cases phase <;> decide)) after
  exact front.append back

#print axioms Sweep.replay

end Crypto.BlsMillerLoop.ARM64
