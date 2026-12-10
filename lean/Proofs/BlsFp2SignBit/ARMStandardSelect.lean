import Proofs.BlsFp2SignBit.ARMStandardCode
import Proofs.BlsFp2SignBit.Arithmetic
import Proofs.BlsFpMul.ARMCorrections
import Proofs.BlsFpNeg.ARM64Serial
import Proofs.Poly1305.ARM64BlockMultiply

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)

def scanCode : List Instr :=
  [.addSubImm .W64 .ADD .x12 .x20 48 false, .moveWide .W64 .MOVZ .x9 0 0] ++
  foldPair ++ foldPair ++ foldPair

def emitCode : List Instr :=
  [.addSubImm .W64 .SUBS .xzr .x9 0 false,
   .ldr .W64 .X64 false .x10 (.Offset .sp 96),
   .ldr .W64 .X64 false .x11 (.Offset .sp 104),
   .condSelect .W64 .CSEL .x10 .x10 .x11 .EQ,
   .str .X64 .x10 (.Offset .x19 0)]

theorem select_split : selectSign = scanCode ++ emitCode := rfl

def scanned (s : State) := runDecoded scanCode s
def selected (s : State) := runDecoded selectSign s

structure ScanFacts (s : State) : Prop where
  reduced : (scanned s).readReg64 .x9 = (readWords s.mem (s.readReg64 .x20 + 48#64)).orReduce
  memory : (scanned s).mem = s.mem
  stack : (scanned s).sp = s.sp
  output : (scanned s).readReg64 .x19 = s.readReg64 .x19
  status : (scanned s).status = s.status
  pc : (scanned s).pc = s.pc + 44#64

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem scan_effect (s : State) (source : TableReads s.mem (s.readReg64 .x20 + 48#64)) : ScanFacts s := by
  have a := source.first
  have b := source.second
  have c := source.third
  have d := source.fourth
  have e := source.fifth
  have f := source.sixth
  simp (config := {decide := true}) only [State.readReg64, Arm64.Reg.x20, Arm64.RegFile.read,
    BitVec.reduceBEq, if_false, BitVec.add_assoc, BitVec.reduceAdd] at a b c d e f
  constructor <;>
    simp (config := {decide := true}) [scanned, scanCode, foldPair, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide, Arm64.execLdp, Arm64.execLogicalShift,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.readSized, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x19, Arm64.Reg.x20,
      readWords, Words.orReduce, addWithCarry64_add, BitVec.add_assoc, BitVec.or_assoc, a, b, c, d, e, f]

structure EmitFacts (initial final : State) : Prop where
  memory : final.mem = initial.mem.write64 (initial.readReg64 .x19)
    (if initial.readReg64 .x9 = 0#64 then initial.mem.read64 (initial.sp + 96#64)
      else initial.mem.read64 (initial.sp + 104#64))
  stack : final.sp = initial.sp
  status : final.status = initial.status
  pc : final.pc = initial.pc + 20#64

private theorem zero_cmp (w : BitVec 64) :
    (Arm64.evalAddSub .W64 .SUBS w 0).2.map Arm64.PState.z = some (w == 0#64) := by
  have same : BitVec.setWidth 64 (1#65 + (18446744073709551615#65 + BitVec.setWidth 65 w)) = w := by
    bv_kernel
  simp [Arm64.evalAddSub, Arm64.AddWithCarry64, same]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem emit_effect (s : State) (aligned : s.spAligned = true)
    (first : s.mem.canRead (s.sp + 96#64) 8 = true)
    (second : s.mem.canRead (s.sp + 104#64) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x19) 8 = true) :
    EmitFacts s (runDecoded emitCode s) := by
  have result (a : BitVec 64) :
      (Arm64.AddWithCarry64 a 18446744073709551615#64 true).2.z = (a == 0#64) := by
    have h := zero_cmp a
    change some (Arm64.AddWithCarry64 a 18446744073709551615#64 true).2.z = _ at h
    exact Option.some.inj h
  simp only [State.spAligned] at aligned
  simp (config := {decide := true}) only [State.readReg64, State.readReg, Arm64.Reg.x19,
    Arm64.RegFile.read, BitVec.reduceBEq, if_false] at write
  constructor <;>
    simp (config := {decide := true}) [emitCode, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.execLdr, Arm64.execStr, Arm64.execCondSelect, Arm64.ConditionHolds,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.readSized, Arm64.Memory.writeSized,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
      State.setPState, State.setMem, State.spAligned, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x19, Arm64.Reg.xzr,
      aligned, first, second, write, BitVec.add_assoc, Arm64.evalAddSub, result]

end Crypto.BlsFp2SignBit.ARM64.StandardCall
