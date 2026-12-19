import Proofs.Secp256k1Verify.Spills
import Proofs.Secp256k1Verify.ARMEntry

namespace Crypto.Secp256k1.Verify.ARM64

open ECDH.ARM64 (keeps_status)
open Crypto.Poly1305.ARM64 (routineImage)
open Crypto.Secp256k1.PublicKey (valid orderWords)
open Crypto.HMACSHA256 (regionSlice_valid)

open Arm64
open Crypto.ARM64.Imported (runDecoded caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_word restoreState restoreRegs
  savedRegister restored_register decodedEvents)
open Crypto.Poly1305.ARM64 (callerLeave releaseLocals leave_caller checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.Secp256k1.PointMul.ARM64 (aligned_saves)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000


open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append restoreCode restore_code_events frameReturnEvents)
open Crypto.Poly1305.ARM64 (addImm release_locals)
open ECDH.ARM64 (run_append)

structure Restored (s u t : State) : Prop where
  status : t.readReg64 .x0 = u.readReg64 .x0
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  memory : t.mem = u.mem
  live : t.status = .Running
  platform : t.readReg64 .x18 = u.readReg64 .x18

attribute [local irreducible] runDecoded

private theorem readable_spills {base dst : BitVec 64} {s u : State} (c : Initial base s)
    (stack : u.sp = s.sp - 928#64) (kept : Spills (framed s).mem u.mem (s.sp - 96#64) dst 96)
    (i : Fin 12) : u.mem.canRead (u.sp + 832#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have frameAt : u.sp + 832#64 = s.sp - 96#64 := by rw [stack]; bv_omega
  rw [frameAt,kept.readable _ (by have := i.isLt; omega)]
  apply frame_can_read c
  have fits : 832 + 8 * i.val + 8 ≤ (frame s).bytes := by
    change 832 + 8 * i.val + 8 ≤ 928
    have := i.isLt
    omega
  have access := caller_region_read _ _ c.frameRead.valid c.frameRead.read _ _ fits
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at access
  change s.mem.canRead ((frame s).base + 832#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true at access
  rw [show (frame s).base + 832#64 = s.sp - 96#64 from spills_base s] at access
  exact access

theorem restore_result {base dst : BitVec 64} {s u : State} (c : Initial base s)
    (stack : u.sp = s.sp - 928#64) (live : u.status = .Running)
    (kept : Spills (framed s).mem u.mem (s.sp - 96#64) dst 96) :
    Restored s u (runDecoded closing u) := by
  have frameAt : u.sp + 832#64 = s.sp - 96#64 := by rw [stack]; bv_omega
  have aligned : ((u.sp + 832#64) &&& 15#64 == 0#64) = true := by
    rw [frameAt]
    exact beq_iff_eq.mpr (aligned_saves c.aligned)
  have readable := readable_spills c stack kept
  have serial : runDecoded closing u = restoreState (releaseLocals u 832) 96#64 :=
    leave_caller u 832 aligned readable
  have atSaved (i : Fin 12) :
      u.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    rw [kept.read _ (by have := i.isLt; omega), (framed_effect c).memory, frameMem]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  constructor
  · rw [serial, keeps_status]
    rfl
  · rw [serial]
    change u.mem.read64 (u.sp + 832#64 + 8#64) = _
    rw [frameAt]
    exact atSaved ⟨1, by decide⟩
  · rw [serial]
    change u.sp + 832#64 + 96#64 = s.sp
    rw [frameAt]
    exact BitVec.sub_add_cancel _ _
  · intro i
    rw [serial, restored_register]
    change u.mem.read64 (u.sp + 832#64 + BitVec.ofNat 64 (8 * i.val)) = _
    rw [frameAt]
    exact atSaved i
  · rw [serial]; rfl
  · rw [serial]; exact live
  · rw [serial]
    simp (config := {decide := true}) [restoreState,restoreRegs,State.readReg64,State.writeReg64,
      State.setPC,RegFile.read,RegFile.write,releaseLocals,State.advancePC]

private theorem release_event (s : State) :
    instructionObservation (addImm .sp .sp 832) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp + 832#64, []⟩ := by
  change (⟨s.pc, (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 832) s).pc, s.sp,
    (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 832) s).sp, []⟩ : InstructionObservation) = _
  rw [release_locals]
  rfl

theorem caller_return_events {base dst : BitVec 64} {s t : State}
    (c : Initial base s) (kept : Spills (framed s).mem t.mem (s.sp - 96#64) dst 96)
    (stack : t.sp = s.sp - 928#64)
    (returns : (runDecoded (callerLeave 832) t).pc = s.readReg64 .lr) :
    decodedEvents (callerLeave 832) t =
      ⟨t.pc, t.pc + 4#64, t.sp, t.sp + 832#64, []⟩ ::
        frameReturnEvents (t.pc + 4#64) (t.sp + 832#64) 96#64 (s.readReg64 .lr) := by
  have frameAt : t.sp + 832#64 = s.sp - 96#64 := by rw [stack]; bv_omega
  have aligned : ((t.sp + 832#64) &&& 15#64 == 0#64) = true := by
    rw [frameAt]
    exact beq_iff_eq.mpr (aligned_saves c.aligned)
  have readable := readable_spills c stack kept
  have returned : runDecoded (callerLeave 832) t = restoreState (releaseLocals t 832) 96#64 :=
    leave_caller _ _ aligned readable
  have link : (releaseLocals t 832).mem.read64 ((releaseLocals t 832).sp + 8#64) =
      s.readReg64 .lr := by
    rw [returned] at returns
    exact returns
  change instructionObservation (addImm .sp .sp 832) t ::
    decodedEvents (restoreCode 96#64) (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 832) t) = _
  have outAligned : (releaseLocals t 832).spAligned = true := aligned
  have outReadable (i : Fin 12) : (releaseLocals t 832).mem.canRead
      ((releaseLocals t 832).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := readable i
  rw [release_event, release_locals, restore_code_events _ _ outAligned outReadable, link]
  rfl



end Crypto.Secp256k1.Verify.ARM64
