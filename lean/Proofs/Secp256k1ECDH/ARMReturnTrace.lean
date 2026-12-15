import Proofs.Secp256k1ECDH.ARMGateTrace

namespace Crypto.Secp256k1.ECDH.ARM64

open Crypto.Secp256k1.PublicKey (order valid orderWords orderWords_value limbOr limbOr_zero accept_limbs)

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restoreCode restoreState
  restore_code_events frameReturnEvents)
open Crypto.Poly1305.ARM64 (callerLeave addImm releaseLocals release_locals leave_caller)
open Crypto.Secp256k1.PointMul.ARM64 (aligned_saves)

set_option maxRecDepth 21000
set_option maxHeartbeats 1400000

private theorem release_event (s : State) :
    instructionObservation (addImm .sp .sp 288) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp + 288#64, []⟩ := by
  change (⟨s.pc, (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 288) s).pc, s.sp,
    (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 288) s).sp, []⟩ : InstructionObservation) = _
  rw [release_locals]
  rfl

private theorem caller_return_events {base : BitVec 64} {s t : State} {trace : List InstructionObservation}
    (c : Initial base s) (path : LinkedExecution (imagesAt base) s trace t)
    (stack : t.sp = s.sp - 384#64)
    (returns : (runDecoded (callerLeave 288) t).pc = s.readReg64 .lr) :
    decodedEvents (callerLeave 288) t =
      ⟨t.pc, t.pc + 4#64, t.sp, t.sp + 288#64, []⟩ ::
        frameReturnEvents (t.pc + 4#64) (t.sp + 288#64) 96#64 (s.readReg64 .lr) := by
  have frameAt : t.sp + 288#64 = s.sp - 96#64 := by rw [stack]; bv_omega
  have aligned : ((t.sp + 288#64) &&& 15#64 == 0#64) = true := by
    rw [frameAt]
    exact beq_iff_eq.mpr (aligned_saves c.aligned)
  have rights := run_keeps_rights path
  have readable (i : Fin 12) : t.mem.canRead (t.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [frameAt]
    apply rights.read
    have fits : 1216 + 8 * i.val + 8 ≤ (frame s).bytes := by
      change 1216 + 8 * i.val + 8 ≤ 1312
      have := i.isLt
      omega
    have access := caller_region_read _ _ c.frameRead.valid c.frameRead.read _ _ fits
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at access
    change s.mem.canRead ((frame s).base + 1216#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true at access
    rw [show (frame s).base + 1216#64 = s.sp - 96#64 from spills_base s] at access
    exact access
  have returned : runDecoded (callerLeave 288) t = restoreState (releaseLocals t 288) 96#64 :=
    leave_caller _ _ aligned readable
  have link : (releaseLocals t 288).mem.read64 ((releaseLocals t 288).sp + 8#64) =
      s.readReg64 .lr := by
    rw [returned] at returns
    exact returns
  change instructionObservation (addImm .sp .sp 288) t ::
    decodedEvents (restoreCode 96#64) (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 288) t) = _
  have outAligned : (releaseLocals t 288).spAligned = true := aligned
  have outReadable (i : Fin 12) : (releaseLocals t 288).mem.canRead
      ((releaseLocals t 288).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := readable i
  rw [release_event, release_locals, restore_code_events _ _ outAligned outReadable, link]
  rfl

theorem return_pair {base : BitVec 64} {s t x y : State} {e f : List InstructionObservation}
    (cs : Initial base s) (ct : Initial base t) (runS : LinkedExecution (imagesAt base) s e x)
    (runT : LinkedExecution (imagesAt base) t f y)
    (pc : x.pc = y.pc) (sp : s.sp = t.sp) (lr : s.readReg64 .lr = t.readReg64 .lr)
    (spS : x.sp = s.sp - 384#64) (spT : y.sp = t.sp - 384#64)
    (retS : (runDecoded (callerLeave 288) x).pc = s.readReg64 .lr)
    (retT : (runDecoded (callerLeave 288) y).pc = t.readReg64 .lr) :
    decodedEvents (callerLeave 288) x = decodedEvents (callerLeave 288) y := by
  have ends := spS.trans ((congrArg (· - 384#64) sp).trans spT.symm)
  rw [caller_return_events cs runS spS retS, caller_return_events ct runT spT retT, pc, ends, lr]

end Crypto.Secp256k1.ECDH.ARM64
