import Proofs.Ed25519PublicKey.ARM64PointCalls
import Proofs.SHA512Block.ARM64SeedFrame

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)

def captureSetup : List Arm64.Instr :=
  [.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0, .addSubImm .W64 .ADD .x15 .sp 0#12 false]

def snapshotCoordinate (src : Arm64.Reg) (sourceOffset destOffset : Nat) : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x13 src (BitVec.ofNat 12 sourceOffset) false,
    .addSubImm .W64 .ADD .x14 .x15 (BitVec.ofNat 12 destOffset) false,
    .ldp .W64 false .x9 .x10 (.Offset .x13 0), .ldp .W64 false .x11 .x12 (.Offset .x13 16#64),
    .stp .W64 .x9 .x10 (.Offset .x14 0), .stp .W64 .x11 .x12 (.Offset .x14 16#64)]

def pointSnapshotLeft : List Arm64.Instr :=
  (List.range 4).flatMap (fun i => snapshotCoordinate .x1 (32*i) (32*i))

def pointSnapshotRight : List Arm64.Instr :=
  (List.range 4).flatMap (fun i => snapshotCoordinate .x2 (32*i) (128 + 32*i))

theorem pointSnapshots_decode (op : PointOperation) :
    checkStraightLine (pointProgram op) 32 captureSetup = true ∧
      checkStraightLine (pointProgram op) 40 pointSnapshotLeft = true ∧
      (op = .addition → checkStraightLine (pointProgram op) 136 pointSnapshotRight = true) := by
  cases op
  · exact ⟨by decide +kernel, by decide +kernel, fun _ => by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, fun impossible => nomatch impossible⟩

def snapshotSrc (s : Arm64.State) (src : Arm64.Reg) (off : Nat) :=
  s.readReg64 src + (BitVec.ofNat 12 off).zeroExtend 64

def snapshotDst (s : Arm64.State) (off : Nat) :=
  s.readReg64 .x15 + (BitVec.ofNat 12 off).zeroExtend 64

structure CoordinateSnapshotGrant (s : Arm64.State) (src : Arm64.Reg) (sourceOffset destOffset : Nat) : Prop where
  read : ∀ i : Fin 4, s.mem.canRead (snapshotSrc s src sourceOffset + BitVec.ofNat 64 (8*i.val)) 8 = true
  write : ∀ i : Fin 4, s.mem.canWrite (snapshotDst s destOffset + BitVec.ofNat 64 (8*i.val)) 8 = true

def copiedCoordinate (s : Arm64.State) (source target : BitVec 64) : Arm64.Memory :=
  let first := s.mem.write64 target (s.mem.read64 source)
  let second := first.write64 (target + 8#64) (s.mem.read64 (source + 8#64))
  let third := second.write64 (target + 16#64) (s.mem.read64 (source + 16#64))
  third.write64 (target + 24#64) (s.mem.read64 (source + 24#64))

structure CoordinateSnapshotView (s out : Arm64.State) (src : Arm64.Reg) (sourceOffset destOffset : Nat) : Prop where
  memory : out.mem = copiedCoordinate s (snapshotSrc s src sourceOffset) (snapshotDst s destOffset)
  left : out.readReg64 .x1 = s.readReg64 .x1
  right : out.readReg64 .x2 = s.readReg64 .x2
  localBase : out.readReg64 .x15 = s.readReg64 .x15
  target : out.readReg64 .x19 = s.readReg64 .x19
  stack : out.sp = s.sp
  pc : out.pc = s.pc + 24#64
  status : out.status = s.status
  scalar : out.readReg64 .x20 = s.readReg64 .x20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem snapshotCoordinate_effect (s : Arm64.State) (src : Arm64.Reg) (so dst : Nat)
    (operand : src = .x1 ∨ src = .x2) (ready : CoordinateSnapshotGrant s src so dst) :
    CoordinateSnapshotView s (runDecoded (snapshotCoordinate src so dst) s) src so dst := by
  have ra := ready.read ⟨0, by decide⟩
  have rb := ready.read ⟨1, by decide⟩
  have rc := ready.read ⟨2, by decide⟩
  have rd := ready.read ⟨3, by decide⟩
  have wa := ready.write ⟨0, by decide⟩
  have wb := ready.write ⟨1, by decide⟩
  have wc := ready.write ⟨2, by decide⟩
  have wd := ready.write ⟨3, by decide⟩
  rcases operand with rfl | rfl <;>
    simp (config := {decide := true}) [snapshotSrc, snapshotDst, Arm64.State.readReg64, Arm64.RegFile.read,
      BitVec.add_assoc] at ra rb rc rd wa wb wc wd <;>
    constructor <;>
    simp (config := {decide := true}) [snapshotCoordinate, snapshotSrc, snapshotDst, copiedCoordinate,
      runDecoded, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.execAddSubImm,
      Arm64.evalAddSub, addWithCarry64_add, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.readReg64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.readReg, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.State.advancePC, Arm64.State.setMem, Arm64.Memory.readSized, Arm64.Memory.writeSized,
      ra, rb, rc, rd, wa, wb, wc, wd, BitVec.add_assoc]

end Crypto.Ed25519.PublicKey.ARM64
