import Proofs.Ed25519PublicKey.ARM64PublicKeyReference

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Reference.SHA512Block (Word)

private theorem expandArgs_effect (s : Arm64.State) :
    let out := linkedBranch (runDecoded publicKeyExpandArgs s) (832#64 - 44#64)
    out.readReg64 .x19 = s.readReg64 .x1 ∧ out.readReg64 .x0 = s.sp ∧
      out.readReg64 .x1 = s.readReg64 .x0 ∧ out.sp = s.sp ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [publicKeyExpandArgs, linkedBranch, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddSub,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add]

private theorem multiplyArgs_effect (s : Arm64.State) :
    let out := linkedBranch (runDecoded publicKeyMultiplyArgs s) (2352#64 - 60#64)
    out.readReg64 .x0 = s.sp + 64#64 ∧ out.readReg64 .x1 = s.sp ∧ out.readReg64 .x2 = s.pc + 6064#64 ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.sp = s.sp ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [publicKeyMultiplyArgs, linkedBranch, runDecoded, Arm64.execInstWithSvc,
    Arm64.evalAddSub, Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add,
    BitVec.add_assoc]

private theorem encodeArgs_effect (s : Arm64.State) :
    let out := linkedBranch (runDecoded publicKeyEncodeArgs s) (3760#64 - 72#64)
    out.readReg64 .x0 = s.readReg64 .x19 ∧ out.readReg64 .x1 = s.sp + 64#64 ∧
      out.sp = s.sp ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [publicKeyEncodeArgs, linkedBranch, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddSub,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add]

theorem publicKeyExpand_arguments (s : Arm64.State) :
    let out := publicKeyExpandEntry s
    let saved := publicKeySaved s
    out.readReg64 .x19 = saved.readReg64 .x1 ∧ out.readReg64 .x0 = saved.sp ∧
      out.readReg64 .x1 = saved.readReg64 .x0 ∧ out.sp = saved.sp ∧ out.mem = saved.mem :=
  expandArgs_effect (publicKeySaved s)

theorem publicKeyMultiply_arguments (windows : Bool) (s : Arm64.State) :
    let out := publicKeyMultiplyEntry windows s
    let before := publicKeyExpanded windows s
    out.readReg64 .x0 = before.sp + 64#64 ∧ out.readReg64 .x1 = before.sp ∧
      out.readReg64 .x2 = before.pc + 6064#64 ∧ out.readReg64 .x19 = before.readReg64 .x19 ∧
      out.sp = before.sp ∧ out.mem = before.mem :=
  multiplyArgs_effect (publicKeyExpanded windows s)

theorem publicKeyEncode_arguments (windows : Bool) (s : Arm64.State) :
    let out := publicKeyEncodeEntry windows s
    let before := publicKeyMultiplied windows s
    out.readReg64 .x0 = before.readReg64 .x19 ∧ out.readReg64 .x1 = before.sp + 64#64 ∧
      out.sp = before.sp ∧ out.mem = before.mem :=
  encodeArgs_effect (publicKeyMultiplied windows s)

private theorem point_same {s t : Arm64.State} (p : Word) (memory : s.mem = t.mem) :
    pointAt s p = pointAt t p := by unfold pointAt fieldAt; rw [memory]

attribute [local irreducible] publicKeyExpanded publicKeyMultiplied

set_option maxRecDepth 8192 in
theorem publicKeyEncode_point (windows : Bool) (s : Arm64.State)
    (restored : (publicKeyMultiplied windows s).sp = (publicKeyMultiplyEntry windows s).sp) :
    encodingPoint (publicKeyEncodeEntry windows s) =
      pointAt (publicKeyMultiplied windows s) ((publicKeyMultiplyEntry windows s).readReg64 .x0) := by
  have multiply := publicKeyMultiply_arguments windows s
  have encode := publicKeyEncode_arguments windows s
  unfold encodingPoint
  rw [encode.2.1, restored, multiply.2.2.2.2.1, multiply.1]
  exact point_same _ encode.2.2.2

end Crypto.Ed25519.PublicKey.ARM64
