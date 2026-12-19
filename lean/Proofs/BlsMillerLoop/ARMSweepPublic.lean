import Proofs.BlsMillerLoop.ARMOnRow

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

theorem Sweep.length (phase : Sweep) (s : Arm64.State) : (phase.events s).length = 3 := rfl

theorem Sweep.seen (phase : Sweep) (s : Arm64.State) :
    phase.events s =
      [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩,
       ⟨s.pc+4#64,s.pc+8#64,s.sp,s.sp,[]⟩,
       ⟨s.pc+8#64,(phase.advance s).pc,s.sp,(phase.advance s).sp,[]⟩] := by
  have pc := (bumped s).2.2.2.1
  have sp := (bumped s).2.2.2.2.1
  change ([⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩,
       ⟨s.pc+4#64,(runDecoded bump s).pc,s.sp,(runDecoded bump s).sp,[]⟩,
       ⟨(runDecoded bump s).pc,(phase.advance s).pc,(runDecoded bump s).sp,(phase.advance s).sp,[]⟩] : List Crypto.ARM64.Imported.InstructionObservation) = _
  rw [pc,sp]

theorem Sweep.public (phase : Sweep) {s t : Arm64.State} {base : Word} {b : Buffers} {i : Nat}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (left : Advanced phase base b i s (phase.advance s))
    (right : Advanced phase base b i t (phase.advance t)) :
    phase.events s = phase.events t := by
  rw [phase.seen,phase.seen t,left.pc,right.pc,left.stack,right.stack,pc,sp]

#print axioms Sweep.length
#print axioms Sweep.seen
#print axioms Sweep.public

end Crypto.BlsMillerLoop.ARM64
