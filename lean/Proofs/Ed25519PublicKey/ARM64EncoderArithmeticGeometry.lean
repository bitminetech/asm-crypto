import Proofs.Ed25519PublicKey.ARM64EncodeReference

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.AES128CTR.ARM64 (nativeSaved)
open Crypto.Reference.SHA512Block (Word)

structure EncodeCallGeometry (s entry : Arm64.State) (dst src inverse : Word) : Prop where
  destination : entry.readReg64 .x0 = dst
  source : entry.readReg64 .x1 = src
  other : entry.readReg64 .x2 = inverse
  resultPointer : entry.readReg64 .x19 = s.readReg64 .x19
  pointPointer : entry.readReg64 .x20 = s.readReg64 .x20
  stack : entry.sp = s.sp
  memory : entry.mem = s.mem

private theorem xCall_geometry (s : Arm64.State) :
    EncodeCallGeometry s (encodeCallEntry 68 1296#64 encodeXArgs s)
      (s.sp + 32#64) (s.readReg64 .x20) s.sp := by
  have code : encodeXArgs = [.addSubImm .W64 .ADD .x0 .sp 32#12 false,
    .logicalShift .W64 .ORR .x1 .xzr .x20 .LSL 0, .addSubImm .W64 .ADD .x2 .sp 0#12 false] := rfl
  constructor <;>
    simp (config := {decide := true}) [encodeCallEntry, code, linkedBranch, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write]

private theorem yCall_geometry (s : Arm64.State) :
    EncodeCallGeometry s (encodeCallEntry 84 1296#64 encodeYArgs s)
      (s.sp + 64#64) (s.readReg64 .x20 + 32#64) s.sp := by
  have code : encodeYArgs = [.addSubImm .W64 .ADD .x0 .sp 64#12 false,
    .addSubImm .W64 .ADD .x1 .x20 32#12 false, .addSubImm .W64 .ADD .x2 .sp 0#12 false] := rfl
  constructor <;>
    simp (config := {decide := true}) [encodeCallEntry, code, linkedBranch, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64,
      Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

theorem encXEntry_geometry (base : Word) (s : Arm64.State) :
    let prior := encPowered base s
    EncodeCallGeometry prior (encXEntry base s) (prior.sp + 32#64) (prior.readReg64 .x20) prior.sp :=
  xCall_geometry _

theorem encYEntry_geometry (base : Word) (s : Arm64.State) :
    let prior := encX base s
    EncodeCallGeometry prior (encYEntry base s) (prior.sp + 64#64) (prior.readReg64 .x20 + 32#64) prior.sp :=
  yCall_geometry _

private theorem freezeCall_geometry (s : Arm64.State) (off : BitVec 12) (site : Nat) :
    EncodeCallGeometry s (encodeCallEntry site 1168#64 (encodeFreezeArgs off) s)
      (s.sp + off.zeroExtend 64) (s.sp + off.zeroExtend 64) (s.readReg64 .x2) := by
  have code : encodeFreezeArgs off = [.addSubImm .W64 .ADD .x0 .sp off false,
    .addSubImm .W64 .ADD .x1 .sp off false] := rfl
  constructor <;>
    simp (config := {decide := true}) [encodeCallEntry, code, linkedBranch, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64,
      Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

theorem encFreezeX_geometry (base : Word) (s : Arm64.State) :
    let prior := encY base s
    EncodeCallGeometry prior (encFreezeXEntry base s) (prior.sp + 32#64) (prior.sp + 32#64) (prior.readReg64 .x2) :=
  freezeCall_geometry _ 32#12 96

theorem encFreezeY_geometry (base : Word) (s : Arm64.State) :
    let prior := encCanonX base s
    EncodeCallGeometry prior (encFreezeYEntry base s) (prior.sp + 64#64) (prior.sp + 64#64) (prior.readReg64 .x2) :=
  freezeCall_geometry _ 64#12 108

structure EncodeAfterCall (s out : Arm64.State) : Prop where
  stack : out.sp = s.sp
  outputPtr : out.readReg64 .x19 = s.readReg64 .x19
  pointPtr : out.readReg64 .x20 = s.readReg64 .x20

theorem EncodeCallGeometry.mul {s entry : Arm64.State} {dst src inv : Word}
    (args : EncodeCallGeometry s entry dst src inv) (access : FieldAccess .mul entry) :
    EncodeAfterCall s (runDecoded (fieldOperations .mul) entry) := by
  have native := field_result .mul entry access
  exact ⟨native.stack.trans args.stack, (native.keeps.regs 19 (by decide : nativeSaved 19 = true)).trans args.resultPointer,
    (native.keeps.regs 20 (by decide : nativeSaved 20 = true)).trans args.pointPointer⟩

theorem encX_geometry {base s} (path : PointEncodePlacement base s) :
    EncodeAfterCall (encPowered base s) (encX base s) :=
  (encXEntry_geometry base s).mul path.xMul

theorem encY_geometry {base s} (path : PointEncodePlacement base s) :
    EncodeAfterCall (encX base s) (encY base s) :=
  (encYEntry_geometry base s).mul path.yMul

theorem EncodeCallGeometry.freeze {s entry : Arm64.State} {dst src inv : Word}
    (args : EncodeCallGeometry s entry dst src inv) (access : Crypto.Ed25519.Freeze.ARM64.Operands entry) :
    EncodeAfterCall s (runDecoded freezeOps entry) := by
  have native := Crypto.Ed25519.Freeze.ARM64.serial entry access
  have registers := Crypto.Ed25519.Freeze.ARM64.frame entry
  exact ⟨native.2.2.1.trans args.stack, (registers.regs 19 (by decide : nativeSaved 19 = true)).trans args.resultPointer,
    (registers.regs 20 (by decide : nativeSaved 20 = true)).trans args.pointPointer⟩

theorem encCanonX_geometry {base s} (path : PointEncodePlacement base s) :
    EncodeAfterCall (encY base s) (encCanonX base s) :=
  (encFreezeX_geometry base s).freeze path.freezeXAccess

theorem encCanonY_geometry {base s} (path : PointEncodePlacement base s) :
    EncodeAfterCall (encCanonX base s) (encCanonY base s) :=
  (encFreezeY_geometry base s).freeze path.freezeYAccess

end Crypto.Ed25519.PublicKey.ARM64
