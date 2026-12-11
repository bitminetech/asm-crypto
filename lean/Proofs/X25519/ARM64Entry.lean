import Proofs.X25519.ARM64Calls
import Proofs.X25519.DecodeWords

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (callerEnter checkStraightLine run_append)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.X25519.Mul.Standard.ARM64 (mov movz)

def saveFrame := callerEnter 512

def loadScalar : List Arm64.Instr :=
  [mov .x20 .x2,
   .ldp .W64 false .x9 .x10 (.Offset .x0 0),
   .ldp .W64 false .x11 .x12 (.Offset .x0 16),
   .logicalImm .W64 .AND .x9 .x9 0xfffffffffffffff8,
   .logicalImm .W64 .AND .x12 .x12 0x7fffffffffffffff,
   .logicalImm .W64 .ORR .x12 .x12 0x4000000000000000,
   .stp .W64 .x9 .x10 (.Offset .sp 0),
   .stp .W64 .x11 .x12 (.Offset .sp 16)]

def loadCoordinate : List Arm64.Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .x1 0),
   .ldp .W64 false .x11 .x12 (.Offset .x1 16),
   .logicalImm .W64 .AND .x12 .x12 0x7fffffffffffffff,
   .stp .W64 .x9 .x10 (.Offset .sp 32),
   .stp .W64 .x11 .x12 (.Offset .sp 48),
   .stp .W64 .x9 .x10 (.Offset .sp 128),
   .stp .W64 .x11 .x12 (.Offset .sp 144)]

def initializePoints : List Arm64.Instr :=
  [movz .x13 1,
   .stp .W64 .x13 .xzr (.Offset .sp 160),
   .stp .W64 .xzr .xzr (.Offset .sp 176),
   .stp .W64 .x13 .xzr (.Offset .sp 64),
   .stp .W64 .xzr .xzr (.Offset .sp 80),
   .stp .W64 .xzr .xzr (.Offset .sp 96),
   .stp .W64 .xzr .xzr (.Offset .sp 112),
   movz .x22 0, movz .x21 254]

set_option maxRecDepth 8192 in
theorem entry_bytes :
    checkStraightLine image 0 saveFrame = true ∧
    checkStraightLine image 32 loadScalar = true ∧
    checkStraightLine image 64 loadCoordinate = true ∧
    checkStraightLine image 92 initializePoints = true := by
  decide +kernel

def blockRead (m : Arm64.Memory) (base : BitVec 64) : Prop :=
  ∀ i : Fin 4, m.canRead (base + BitVec.ofNat 64 (i.val * 8)) 8 = true

def blockWrite (m : Arm64.Memory) (base : BitVec 64) : Prop :=
  ∀ i : Fin 4, m.canWrite (base + BitVec.ofNat 64 (i.val * 8)) 8 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem scalar_copy (s : Arm64.State) (stack : s.spAligned = true)
    (read : blockRead s.mem (s.readReg64 .x0)) (write : blockWrite s.mem s.sp) :
    let out := runDecoded loadScalar s
    out.mem = storeWords s.mem s.sp (clampWords (readWords s.mem (s.readReg64 .x0))) ∧
      out.sp = s.sp ∧ out.readReg64 .x20 = s.readReg64 .x2 ∧
      out.readReg64 .x1 = s.readReg64 .x1 ∧ out.status = s.status ∧ out.pc = s.pc + 32 := by
  unfold Arm64.State.spAligned at stack
  have r0 := read 0
  have r1 := read 1
  have r2 := read 2
  have r3 := read 3
  have w0 := write 0
  have w1 := write 1
  have w2 := write 2
  have w3 := write 3
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at r0 r1 r2 r3 w0 w1 w2 w3
  simp (config := {decide := true}) [loadScalar, runDecoded, mov, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.execStp, Arm64.execLogicalShift, Arm64.execLogicalImm, Arm64.evalLogical,
    Arm64.shiftVal, Arm64.shift64, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.advancePC, Arm64.State.setMem,
    readWords, storeWords, clampWords, Arm64.State.spAligned, BitVec.add_assoc,
    stack, r0, r1, r2, r3, w0, w1, w2, w3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem coordinate_copy (s : Arm64.State) (stack : s.spAligned = true)
    (read : blockRead s.mem (s.readReg64 .x1))
    (saveU : blockWrite s.mem (s.sp + 32)) (saveX3 : blockWrite s.mem (s.sp + 128)) :
    let u := maskCoordinateWords (readWords s.mem (s.readReg64 .x1))
    let out := runDecoded loadCoordinate s
    out.mem = storeWords (storeWords s.mem (s.sp + 32) u) (s.sp + 128) u ∧
      out.sp = s.sp ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧ out.status = s.status ∧
      out.pc = s.pc + 28 := by
  unfold Arm64.State.spAligned at stack
  have r0 := read 0
  have r1 := read 1
  have r2 := read 2
  have r3 := read 3
  have w0 := saveU 0
  have w1 := saveU 1
  have w2 := saveU 2
  have w3 := saveU 3
  have v0 := saveX3 0
  have v1 := saveX3 1
  have v2 := saveX3 2
  have v3 := saveX3 3
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read,
    BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3 v0 v1 v2 v3
  simp (config := {decide := true}) [loadCoordinate, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.execStp, Arm64.execLogicalImm, Arm64.evalLogical,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.State.advancePC, Arm64.State.setMem, readWords, storeWords, maskCoordinateWords,
    Arm64.State.spAligned, BitVec.add_assoc, stack, r0, r1, r2, r3,
    w0, w1, w2, w3, v0, v1, v2, v3]

def pointValues (s : Arm64.State) : Arm64.Memory :=
  let one : Words := ⟨1, 0, 0, 0⟩
  let zero : Words := ⟨0, 0, 0, 0⟩
  let z3 := storeWords s.mem (s.sp + 160) one
  let x2 := storeWords z3 (s.sp + 64) one
  storeWords x2 (s.sp + 96) zero

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem initialize_points (s : Arm64.State) (stack : s.spAligned = true)
    (saveZ3 : blockWrite s.mem (s.sp + 160)) (saveX2 : blockWrite s.mem (s.sp + 64))
    (saveZ2 : blockWrite s.mem (s.sp + 96)) :
    let out := runDecoded initializePoints s
    out.mem = pointValues s ∧ out.sp = s.sp ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = 254 ∧ out.readReg64 .x22 = 0 ∧ out.status = s.status ∧ out.pc = s.pc + 36 := by
  unfold Arm64.State.spAligned at stack
  have r0 := saveZ3 0
  have r1 := saveZ3 1
  have r2 := saveZ3 2
  have r3 := saveZ3 3
  have w0 := saveX2 0
  have w1 := saveX2 1
  have w2 := saveX2 2
  have w3 := saveX2 3
  have v0 := saveZ2 0
  have v1 := saveZ2 1
  have v2 := saveZ2 2
  have v3 := saveZ2 3
  simp (config := {decide := true}) [BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3 v0 v1 v2 v3
  simp (config := {decide := true}) [initializePoints, pointValues, runDecoded, movz,
    Arm64.execInstWithSvc, Arm64.execStp, Arm64.execMoveWide,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.Memory.writeSized, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.advancePC,
    Arm64.State.setMem, storeWords, Arm64.State.spAligned, BitVec.add_assoc, stack,
    r0, r1, r2, r3, w0, w1, w2, w3, v0, v1, v2, v3]

end Crypto.X25519.Ladder.ARM64
