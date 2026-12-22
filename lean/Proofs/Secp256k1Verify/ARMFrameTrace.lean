import Proofs.Secp256k1Verify.ARMWriteCode

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restoreCode restoreState
  restore_code_events frameReturnEvents frameEnterEvents enteredState enter_code save_code_events)
open Crypto.Poly1305.ARM64 (callerLeave addImm releaseLocals release_locals leave_caller callerEnter
  subImm reserveLocals reserve_locals)
open Crypto.Secp256k1.PointMul.ARM64 (aligned_saves)
open Crypto.Secp256k1.PointDouble.ARM64 (move)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open ECDH.ARM64 (run_append Reads)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

theorem frame_event {base : BitVec 64} {s : State} (c : Initial base s) :
    decodedEvents (callerEnter 832) s = frameEnterEvents s.pc s.sp 96#64 ++
      [⟨s.pc + 28#64, s.pc + 32#64, s.sp - 96#64, s.sp - 928#64, []⟩] := by
  rw [callerEnter, decodedEvents_append, save_code_events _ _ c.aligned (aligned_saves c.aligned) (entry_spill_grant c),
    enter_code _ _ c.aligned (aligned_saves c.aligned) (entry_spill_grant c)]
  change frameEnterEvents s.pc s.sp 96#64 ++ [instructionObservation (subImm .sp .sp 832) (enteredState s 96#64)] = _
  unfold instructionObservation
  change frameEnterEvents s.pc s.sp 96#64 ++
    [⟨(enteredState s 96#64).pc, (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 832) (enteredState s 96#64)).pc,
     (enteredState s 96#64).sp, (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 832) (enteredState s 96#64)).sp, []⟩] = _
  rw [reserve_locals]
  have p : (reserveLocals (enteredState s 96#64) 832).pc = s.pc + 32#64 := by
    change s.pc + 28#64 + 4#64 = _
    bv_omega
  have sp : (reserveLocals (enteredState s 96#64) 832).sp = s.sp - 928#64 := by
    change s.sp - 96#64 - 832#64 = _
    bv_omega
  rw [p, sp]
  rfl

theorem save_public {base s t} (c : Initial base s) (d : Initial base t) (stack : s.sp = t.sp) :
    decodedEvents saveCode s = decodedEvents saveCode t := by
  rw [saveCode, frame_event c, frame_event d, c.pc, d.pc, stack]

end Crypto.Secp256k1.Verify.ARM64
