import Proofs.AES128CTR.ARM64Entry
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append enteredState enter_code
  frameEnterEvents frameReturnEvents restore_code_events save_code_events restoreCode)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave reserve_locals reserveLocals release_locals releaseLocals addImm)

def ctrFrameEnterEvents (pc sp : BitVec 64) (locals : BitVec 12) : List InstructionObservation :=
  frameEnterEvents pc sp 96#64 ++
    [⟨pc + 28#64, pc + 32#64, sp - 96#64, sp - 96#64 - locals.zeroExtend 64, []⟩]

def ctrFrameLeaveEvents (pc sp link : BitVec 64) (locals : BitVec 12) : List InstructionObservation :=
  let top := sp + locals.zeroExtend 64
  ⟨pc, pc + 4#64, sp, top, []⟩ :: frameReturnEvents (pc + 4#64) top 96#64 link

theorem ctr_frame_enter_events (s : Arm64.State) (locals : BitVec 12) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writes : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents (callerEnter locals) s = ctrFrameEnterEvents s.pc s.sp locals := by
  rw [callerEnter, decodedEvents_append, save_code_events _ _ aligned frameAligned writes,
    enter_code _ _ aligned frameAligned writes, ctrFrameEnterEvents]
  congr 1
  change [instructionObservation (Crypto.Poly1305.ARM64.subImm .sp .sp locals) (enteredState s 96#64)] = _
  unfold instructionObservation
  let op := Crypto.Poly1305.ARM64.subImm .sp .sp locals
  let saved := enteredState s 96#64
  change [InstructionObservation.mk saved.pc (Crypto.ChaCha20.ARM64.execute op saved).pc
    saved.sp (Crypto.ChaCha20.ARM64.execute op saved).sp (dataAccesses op saved)] = _
  dsimp only [op]
  rw [reserve_locals]
  simp [saved, reserveLocals, enteredState, dataAccesses, Crypto.Poly1305.ARM64.subImm, BitVec.add_assoc]

theorem ctr_frame_leave_events (s : Arm64.State) (locals : BitVec 12) (link : BitVec 64)
    (aligned : ((s.sp + locals.zeroExtend 64) &&& 15#64 == 0#64) = true)
    (reads : ∀ i : Fin 12, s.mem.canRead (s.sp + locals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (savedLink : s.mem.read64 (s.sp + locals.zeroExtend 64 + 8#64) = link) :
    decodedEvents (callerLeave locals) s = ctrFrameLeaveEvents s.pc s.sp link locals := by
  let ready := releaseLocals s locals
  have stack : ready.sp = s.sp + locals.zeroExtend 64 := rfl
  have memory : ready.mem = s.mem := rfl
  have address : ready.pc = s.pc + 4#64 := rfl
  have readyAligned : ready.spAligned = true := aligned
  have readyReads (i : Fin 12) : ready.mem.canRead (ready.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := reads i
  have restore := restore_code_events ready 96#64 readyAligned readyReads
  rw [address, stack, memory, savedLink] at restore
  change instructionObservation (addImm .sp .sp locals) s ::
      decodedEvents (restoreCode 96#64) (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp locals) s) = _
  rw [release_locals, restore, ctrFrameLeaveEvents]
  congr 1
  unfold instructionObservation
  let op := addImm .sp .sp locals
  change InstructionObservation.mk s.pc (Crypto.ChaCha20.ARM64.execute op s).pc
    s.sp (Crypto.ChaCha20.ARM64.execute op s).sp (dataAccesses op s) = _
  dsimp only [op]
  rw [release_locals]
  rfl

end Crypto.AES128CTR.ARM64
