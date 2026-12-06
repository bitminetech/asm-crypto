import Proofs.Ed25519PublicKey.ARM64PointMulLatch
import Proofs.Ed25519PublicKey.ARM64PointSelectTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Reference.SHA512Block (Word)

def latchEvents (pc sp : Word) (i : Fin 256) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
    ⟨pc + 4#64, if 0 < i.val then pc - 96#64 else pc + 8#64, sp, sp, []⟩]

theorem mulLatch_observes (s : Arm64.State) (i : Fin 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    observeDecoded mulLatch s = latchEvents s.pc s.sp i := by
  let arithmetic : Arm64.Instr := .addSubImm .W64 .SUBS .x21 .x21 1#12 false
  let branch : Arm64.Instr := .bCond .GE (-100#64)
  let ready := execute arithmetic s
  have final := mulLatch_effect s i counter
  have nextPC : ready.pc = s.pc + 4#64 := rfl
  have nextSP : ready.sp = s.sp := rfl
  change [instructionObservation arithmetic s, instructionObservation branch ready] = _
  change [InstructionObservation.mk s.pc ready.pc s.sp ready.sp [],
    InstructionObservation.mk ready.pc (afterMulLatch s).pc ready.sp (afterMulLatch s).sp []] = _
  rw [nextPC, nextSP, final.pc, final.sp]
  rfl

theorem mulLatch_public {s t : Arm64.State} (i : Fin 256)
    (left : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (right : t.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    observeDecoded mulLatch s = observeDecoded mulLatch t := by
  rw [mulLatch_observes s i left, mulLatch_observes t i right, pc, sp]

end Crypto.Ed25519.PublicKey.ARM64
