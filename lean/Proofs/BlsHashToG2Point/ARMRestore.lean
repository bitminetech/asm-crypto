import Proofs.BlsHashToG2Point.ARMExit

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.ARM64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

variable {l : Layout} {base top : BitVec 64} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : Arm64.State} {e f : List InstructionObservation}

open Crypto.BlsXmd.ARM64 (Same)
open Crypto.ARM64.SHA (PreservedVectors)
open Crypto.BlsXmd.ARM64 (vector_registers)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister frameReturnEvents)

theorem Exit.saved_word (h : Exit l base c top a s) (p : Initial base g msg dst a) (i : Fin 12) :
    s.mem.read64 (top + BitVec.ofNat 64 (8 * i.val)) = a.readReg64 (savedRegister i.val) := by
  have saved := h.saved
  rw [p.capture.memory] at saved
  rw [p.topEq]
  have small := p.inputs.room.narrow (by decide : 96 ≤ 3008)
  refine (read64_eq_of_cells (n := frameMem a 96#64) _ ?_).trans ?_
  · intro j
    apply saved
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ small.stack _ (by
      change 8 * i.val+j.val < 96
      omega)
  · unfold frameMem
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)

theorem Exit.returned_ok (h : Exit l base c top a s) (p : Initial base g msg dst a) : Returned a s := by
  apply finish_effect a s (h.stack.trans p.topEq) p.aligned h.ready.live
  · intro i
    apply h.frame.access.reads
    have r := p.restore i
    rw [p.topEq] at r
    exact r
  · intro i
    have eq := h.saved_word p i
    rw [p.topEq] at eq
    exact eq

#print axioms Exit.saved_word
#print axioms Exit.returned_ok

end Crypto.BlsHashToG2Point.ARM64.Stages
