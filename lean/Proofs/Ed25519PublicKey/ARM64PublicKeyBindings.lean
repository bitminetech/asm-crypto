import Proofs.Ed25519PublicKey.ARM64PublicKeyCallArgs
import Proofs.Ed25519PublicKey.ARM64PublicKeySave

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.SHA512Block.ARM64 (SeedFrameRestored)
open Crypto.HMACSHA256.ARM64 (savedRegister enteredState)
open Crypto.Poly1305.ARM64 (enter_caller reserveLocals)

private theorem publicKeySaved_destination (s : Arm64.State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (publicKeySaved s).readReg64 .x1 = s.readReg64 .x1 := by
  unfold publicKeySaved publicKeySave
  rw [enter_caller s 192#12 aligned frameAligned writable]
  simp (config := {decide := true}) [enteredState, reserveLocals, Arm64.State.readReg64,
    Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxRecDepth 8192 in
theorem mulReturned_abi (s : Arm64.State)
    (aligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (readable : ∀ i : Fin 12, (mulOutput s).mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (words : ∀ i : Fin 12, (mulOutput s).mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val))
    (stack : (mulOutput s).sp = s.sp - 96#64 - 384#64)
    (status : (mulOutput s).status = s.status) : SeedFrameRestored s (mulOutput s) (mulReturned s) := by
  obtain ⟨pc, sp, live, memory, regs⟩ :=
    Crypto.AES128CTR.ARM64.caller_restores s (mulOutput s) 384#12 aligned readable words stack status
  exact ⟨memory, sp, pc, live, regs⟩

attribute [local irreducible] publicKeySaved publicKeyExpanded publicKeyMultiplied publicKeyEncodeEntry
  publicKeyMultiplyEntry publicKeyExpandEntry

set_option maxRecDepth 8192 in
theorem publicKeyEncode_bindings (windows : Bool) (s : Arm64.State)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (expanded : SeedFrameRestored (publicKeyExpandEntry s) (expandClamped windows (publicKeyExpandEntry s))
      (publicKeyExpanded windows s))
    (multiplied : SeedFrameRestored (publicKeyMultiplyEntry windows s) (mulOutput (publicKeyMultiplyEntry windows s))
      (publicKeyMultiplied windows s)) :
    (publicKeyEncodeEntry windows s).readReg64 .x0 = s.readReg64 .x1 ∧
    encodingPoint (publicKeyEncodeEntry windows s) =
      pointAt (publicKeyMultiplied windows s) ((publicKeyMultiplyEntry windows s).readReg64 .x0) := by
  have dst := publicKeySaved_destination s aligned frameAligned writable
  have expand := (publicKeyExpand_arguments s).1
  have multiply := (publicKeyMultiply_arguments windows s).2.2.2.1
  have encode := (publicKeyEncode_arguments windows s).1
  have x19expanded : (publicKeyExpanded windows s).readReg64 .x19 =
      (publicKeyExpandEntry s).readReg64 .x19 := expanded.registers ⟨2, by decide⟩
  have x19multiplied : (publicKeyMultiplied windows s).readReg64 .x19 =
      (publicKeyMultiplyEntry windows s).readReg64 .x19 := multiplied.registers ⟨2, by decide⟩
  exact ⟨encode.trans (x19multiplied.trans (multiply.trans (x19expanded.trans (expand.trans dst)))),
    publicKeyEncode_point windows s multiplied.stack⟩

end Crypto.Ed25519.PublicKey.ARM64
