import Proofs.Ed25519Sign.ARM64Return
import Proofs.Ed25519Sign.ARM64Entry
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents restoreCode restore_code_events frameReturnEvents)
open Crypto.Poly1305.ARM64 (callerLeave releaseLocals release_locals addImm checkStraightLine)

private def stepEvent (pc sp : Word) (i : Nat) (accesses : List DataAccess) : InstructionObservation :=
  ⟨pc + BitVec.ofNat 64 (4 * i), pc + BitVec.ofNat 64 (4 * (i + 1)), sp, sp, accesses⟩

private def transferPair (write : Bool) (address : Word) : List DataAccess :=
  [⟨write, address, 8⟩, ⟨write, address + 8#64, 8⟩]

def copyTrace (pc sp destination : Word) : List InstructionObservation :=
  [stepEvent pc sp 0 [], stepEvent pc sp 1 [], stepEvent pc sp 2 [],
   stepEvent pc sp 3 (transferPair false (sp + 64#64)),
   stepEvent pc sp 4 (transferPair false (sp + 80#64)),
   stepEvent pc sp 5 (transferPair true destination),
   stepEvent pc sp 6 (transferPair true (destination + 16#64)),
   stepEvent pc sp 7 []]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem copyTrace_shape (s : State) (ready : WriteResultAccess s) :
    decodedEvents writeResult s = copyTrace s.pc s.sp (writeDestination s) := by
  have r0 := ready.source 0
  have r1 := ready.source 1
  have r2 := ready.source 2
  have r3 := ready.source ⟨3, by decide⟩
  have w0 := ready.destination 0
  have w1 := ready.destination 1
  have w2 := ready.destination 2
  have w3 := ready.destination ⟨3, by decide⟩
  simp (config := {decide := true}) [writeSource, writeDestination, State.readReg64, State.readReg,
    RegFile.read, BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3
  simp (config := {decide := true}) [writeResult, writeDestination, copyTrace, stepEvent, transferPair,
    decodedEvents, execute, instructionObservation, dataAccesses, execInstWithSvc, execAddSubImm, execLdp,
    execStp, execMoveWide, evalAddSub, addWithCarry64_add, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, State.readReg64, State.writeReg, State.writeReg64, State.readReg,
    RegFile.read, RegFile.write, State.advancePC, State.setMem, Memory.readSized, Memory.writeSized,
    r0, r1, r2, r3, w0, w1, w2, w3, BitVec.add_assoc]

def restoreTrace (pc sp link : Word) : List InstructionObservation :=
  let saved := sp + 480#64
  let finalSP := saved + 96#64
  [⟨pc, pc + 4#64, sp, saved, []⟩,
   stepEvent pc saved 1 (transferPair false (saved + 80#64)),
   stepEvent pc saved 2 (transferPair false (saved + 64#64)),
   stepEvent pc saved 3 (transferPair false (saved + 48#64)),
   stepEvent pc saved 4 (transferPair false (saved + 32#64)),
   stepEvent pc saved 5 (transferPair false (saved + 16#64)),
   ⟨pc + 24#64, pc + 28#64, saved, finalSP, transferPair false saved⟩,
   ⟨pc + 28#64, link, finalSP, finalSP, []⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
theorem restoreTrace_shape {root s : State} (frame : SavedFrame root s) :
    decodedEvents restore s = restoreTrace s.pc s.sp (root.readReg64 .lr) := by
  let released := releaseLocals s 480#12
  have align : released.spAligned = true := frame.aligned
  have reads : ∀ i : Fin 12, released.mem.canRead (released.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := frame.readable
  have saved : released.mem.read64 (released.sp + 8#64) = root.readReg64 .lr := frame.slots 1
  change instructionObservation (addImm .sp .sp 480#12) s ::
    decodedEvents (restoreCode 96#64) (execute (addImm .sp .sp 480#12) s) = _
  rw [release_locals, restore_code_events _ _ align reads, saved]
  change (⟨s.pc, (execute (addImm .sp .sp 480#12) s).pc, s.sp,
    (execute (addImm .sp .sp 480#12) s).sp, []⟩ : InstructionObservation) :: _ = _
  rw [release_locals]
  change
    [⟨s.pc, s.pc + 4#64, s.sp, s.sp + 480#64, []⟩,
      ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp + 480#64, s.sp + 480#64,
        transferPair false (s.sp + 480#64 + 80#64)⟩,
      ⟨s.pc + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64, s.sp + 480#64, s.sp + 480#64,
        transferPair false (s.sp + 480#64 + 64#64)⟩,
      ⟨s.pc + 4#64 + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64 + 4#64,
        s.sp + 480#64, s.sp + 480#64, transferPair false (s.sp + 480#64 + 48#64)⟩,
      ⟨s.pc + 4#64 + 4#64 + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64,
        s.sp + 480#64, s.sp + 480#64, transferPair false (s.sp + 480#64 + 32#64)⟩,
      ⟨s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64,
        s.sp + 480#64, s.sp + 480#64, transferPair false (s.sp + 480#64 + 16#64)⟩,
      ⟨s.pc + 4#64 + 20#64, s.pc + 4#64 + 24#64, s.sp + 480#64, s.sp + 480#64 + 96#64,
        transferPair false (s.sp + 480#64)⟩,
      ⟨s.pc + 4#64 + 24#64, root.readReg64 .lr, s.sp + 480#64 + 96#64, s.sp + 480#64 + 96#64, []⟩] =
    restoreTrace s.pc s.sp (root.readReg64 .lr)
  simp only [restoreTrace, stepEvent, BitVec.add_assoc]
  rfl

theorem restore_decodes : checkStraightLine program 268 restore = true := by decide +kernel

#print axioms copyTrace_shape
#print axioms restoreTrace_shape

end Crypto.Ed25519.Sign.ARM64
