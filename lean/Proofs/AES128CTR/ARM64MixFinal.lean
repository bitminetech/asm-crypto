import Proofs.AES128CTR.ARM64Mix
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Keccak256.ARM64 (decodeChunk)

private def load (dst base : Arm64.Reg) (displacement : Nat) : Arm64.Instr :=
  .ldr .W64 .X64 false dst (.Offset base (BitVec.ofNat 64 displacement))

private def foldXor (dst arg : Arm64.Reg) : Arm64.Instr :=
  .logicalShift .W64 .EOR dst dst arg .LSL 0

private def finishRow (dst : Arm64.Reg) (i : Nat) (xorLast : Bool) : List Arm64.Instr :=
  [load .x6 .x0 (8 * (i - 1)), load dst .sp (8 * i), foldXor dst .x6] ++
    (if xorLast then [foldXor dst .x9] else [])

def finishColumnsCode : List Arm64.Instr :=
  [load .x9 .x0 56, load .x3 .x0 0, load .x4 .sp 0, foldXor .x4 .x9,
   load .x5 .sp 8, foldXor .x5 .x3, foldXor .x5 .x9] ++
  finishRow .x7 2 false ++ finishRow .x8 3 true ++ finishRow .x10 4 true ++
  finishRow .x11 5 false ++ finishRow .x12 6 false ++ finishRow .x13 7 false

private def colRegisters : Vector Arm64.Reg 8 := #v[.x4, .x5, .x7, .x8, .x10, .x11, .x12, .x13]

def columnResults (s : Arm64.State) : Planes 64 := fun i => s.readReg64 (colRegisters.get i)

def storeColumnsCode : List Arm64.Instr :=
  ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).map fun i =>
    .str .X64 (colRegisters.get i) (.Offset .x0 (BitVec.ofNat 64 (8 * i.val)))

set_option maxRecDepth 4096 in
theorem finish_columns_bound :
    ((mixInstructions.drop (0x9c / 4)).take 27).mapM decodeChunk = some finishColumnsCode ∧
    ((mixInstructions.drop (0x108 / 4)).take 8).mapM decodeChunk = some storeColumnsCode := by
  decide +kernel

def mixBuffer (s : Arm64.State) : BitVec 64 := s.readReg64 .x0

def planeFrom (s : Arm64.State) (base : BitVec 64) : Planes 64 :=
  fun i => s.mem.read64 (base + BitVec.ofNat 64 (8 * i.val))

structure ColumnReads (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  input : ∀ i : Fin 8, s.mem.canRead (mixBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  scratch : ∀ i : Fin 8, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem finish_columns_effect (s : Arm64.State) (reads : ColumnReads s) :
    let out := runDecoded finishColumnsCode s
    columnResults out = xorPlanes (planeFrom s s.sp) (timesX (planeFrom s (mixBuffer s))) ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 108#64 ∧
      mixBuffer out = mixBuffer s ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧
      out.readReg64 .x2 = s.readReg64 .x2 ∧ out.readReg64 .lr = s.readReg64 .lr := by
  have d0 := reads.input 0; have d1 := reads.input 1; have d2 := reads.input 2; have d3 := reads.input 3
  have d4 := reads.input 4; have d5 := reads.input 5; have d6 := reads.input 6; have d7 := reads.input 7
  have t0 := reads.scratch 0; have t1 := reads.scratch 1; have t2 := reads.scratch 2; have t3 := reads.scratch 3
  have t4 := reads.scratch 4; have t5 := reads.scratch 5; have t6 := reads.scratch 6; have t7 := reads.scratch 7
  have aligned : ((s.sp &&& 15#64) == 0#64) = true := reads.aligned
  simp [mixBuffer, Arm64.Reg.x0] at d0 d1 d2 d3 d4 d5 d6 d7
  simp at t0 t1 t2 t3 t4 t5 t6 t7 aligned
  constructor
  · funext i
    fin_cases i <;>
      simp (config := {decide := true}) [finishColumnsCode, finishRow, load, foldXor, runDecoded,
        columnResults, colRegisters, Vector.get, planeFrom, mixBuffer, xorPlanes, timesX,
        Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal,
        Arm64.shift64, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.State.spAligned,
        Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg,
        Arm64.State.readReg, Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
        Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
        aligned, d0, d1, d2, d3, d4, d5, d6, d7, t0, t1, t2, t3, t4, t5, t6, t7, BitVec.xor_assoc]
  · simp (config := {decide := true}) [finishColumnsCode, finishRow, load, foldXor, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal,
      Arm64.shift64, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.State.spAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg,
      Arm64.State.readReg, mixBuffer, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
      Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
      Arm64.Reg.lr, aligned, d0, d1, d2, d3, d4, d5, d6, d7, t0, t1, t2, t3, t4, t5, t6, t7, BitVec.add_assoc]

set_option maxRecDepth 4096 in
theorem store_columns_effect (s : Arm64.State)
    (writes : ∀ i : Fin 8, s.mem.canWrite (mixBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let out := runDecoded storeColumnsCode s
    out.mem = writeWords s.mem (mixBuffer s) (fun i => columnResults s (Fin.ofNat 8 i)) 8 ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 32#64 ∧
      mixBuffer out = mixBuffer s ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧
      out.readReg64 .x2 = s.readReg64 .x2 ∧ out.readReg64 .lr = s.readReg64 .lr := by
  have d0 := writes 0; have d1 := writes 1; have d2 := writes 2; have d3 := writes 3
  have d4 := writes 4; have d5 := writes 5; have d6 := writes 6; have d7 := writes 7
  simp (config := {decide := true}) [mixBuffer, Arm64.Reg.x0] at d0 d1 d2 d3 d4 d5 d6 d7
  simp (config := {decide := true}) [storeColumnsCode, colRegisters, Vector.get, columnResults, mixBuffer,
    runDecoded, Arm64.execInstWithSvc, Arm64.execStr, Arm64.Memory.writeSized, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Reg.x0, Arm64.Reg.x4,
    Arm64.Reg.x5, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
    writeWords, d0, d1, d2, d3, d4, d5, d6, d7, BitVec.add_assoc]

end Crypto.AES128CTR.ARM64
