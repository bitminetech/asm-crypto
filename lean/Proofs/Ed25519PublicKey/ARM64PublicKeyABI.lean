import Proofs.Ed25519PublicKey.ARM64PublicKeyExecution

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Poly1305.ARM64 (leave_caller releaseLocals)
open Crypto.HMACSHA256.ARM64 (restoreState restoreRegs restored_register)
open Crypto.Reference.SHA512Block (Word)

private theorem statusEffect (s : Arm64.State) :
    Crypto.ARM64.Imported.runDecoded publicKeyStatusCode s = (s.writeReg64 .x0 0#64).advancePC := rfl

structure PublicKeySavedFrame (s ready : Arm64.State) : Prop where
  stack : ready.sp = s.sp - 288#64
  aligned : ((ready.sp + 192#64) &&& 15#64 == 0#64) = true
  readable : ∀ i : Fin 12, ready.mem.canRead (ready.sp + 192#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  slots : ∀ i : Fin 12, ready.mem.read64 (ready.sp + 192#64 + BitVec.ofNat 64 (8 * i.val)) =
    s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)

structure PublicKeyABI (s out : Arm64.State) : Prop where
  stack : out.sp = s.sp
  link : out.pc = s.readReg64 .lr
  regs : ∀ i : Fin 12, out.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
    s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)
  status : out.readReg64 .x0 = 0#64
  live : out.status = s.status

def markPublicKeyResult (s : Arm64.State) :=
  Crypto.ARM64.Imported.runDecoded publicKeyStatusCode s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem epilogueABI (s encoded : Arm64.State) (live : encoded.status = s.status)
    (frame : PublicKeySavedFrame s (markPublicKeyResult encoded)) :
    let out := Crypto.ARM64.Imported.runDecoded publicKeyRestore (markPublicKeyResult encoded)
    PublicKeyABI s out ∧ out.mem = encoded.mem := by
  let ready := markPublicKeyResult encoded
  let released := releaseLocals ready 192#12
  have status := statusEffect (encoded)
  have releaseSP : released.sp = ready.sp + 192#64 := rfl
  have releaseMem : released.mem = ready.mem := rfl
  change PublicKeyABI s (Crypto.ARM64.Imported.runDecoded publicKeyRestore ready) ∧
    (Crypto.ARM64.Imported.runDecoded publicKeyRestore ready).mem = encoded.mem
  have actual : Crypto.ARM64.Imported.runDecoded publicKeyRestore ready = restoreState released 96#64 :=
    leave_caller ready 192#12 frame.aligned frame.readable
  rw [actual]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change released.sp + 96#64 = s.sp
    rw [releaseSP, frame.stack, BitVec.add_assoc]
    exact BitVec.sub_add_cancel _ _
  · change released.mem.read64 (released.sp + 8#64) = s.readReg64 .lr
    rw [releaseMem, releaseSP]
    exact frame.slots ⟨1, by decide⟩
  · intro i
    rw [restored_register, releaseMem, releaseSP]
    exact frame.slots i
  · have zero : ready.readReg64 .x0 = 0#64 := by
      unfold ready markPublicKeyResult
      rw [status]
      simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.State.writeReg64,
        Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]
    simpa (config := {decide := true}) [restoreState, restoreRegs, released, releaseLocals,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write] using zero
  · change (encoded).status = s.status
    exact live
  · rfl

attribute [local irreducible] publicKeyEncoded

theorem publicKeyReturned_abi (windows : Bool) (base : Word) (s : Arm64.State)
    (live : (publicKeyEncoded windows base s).status = s.status)
    (frame : PublicKeySavedFrame s (publicKeyReadyReturn windows base s)) :
    PublicKeyABI s (publicKeyReturned windows base s) ∧
      (publicKeyReturned windows base s).mem = (publicKeyEncoded windows base s).mem :=
  epilogueABI s (publicKeyEncoded windows base s) live frame

end Crypto.Ed25519.PublicKey.ARM64
