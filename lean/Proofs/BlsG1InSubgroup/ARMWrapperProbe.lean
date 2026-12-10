import Proofs.BlsG1InSubgroup.ARMWrapperCode

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State Reg Instr)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.BlsG1Add.ARM64 (boolWord isZero zero_register)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.ARM64 (Reads)

inductive Probe where
  | input
  | product
  | sum

def Probe.src : Probe → Reg
  | .input => .x19
  | .product | .sum => .sp

def Probe.offset : Probe → BitVec 12
  | .input | .product => 96
  | .sum => 144

def Probe.address (probe : Probe) (s : State) : Word :=
  s.readReg64 probe.src + probe.offset.zeroExtend 64

def Probe.scan (probe : Probe) : List Instr :=
  [addImm .x12 probe.src probe.offset,.moveWide .W64 .MOVZ .x9 0#16 0] ++
    (List.replicate 3 BlsG1Double.ARM64.testPair).flatten

theorem Probe.scan_effect (probe : Probe) (s : State)
    (read : Reads s.mem (probe.address s)) :
    (runDecoded probe.scan s).readReg64 .x9 = (readWords s.mem (probe.address s)).orReduce := by
  have r₀ := read 0
  have r₁ := read 1
  have r₂ := read 2
  have r₃ := read 3
  have r₄ := read 4
  have r₅ := read 5
  cases probe <;>
    simp (config := {decide := true}) [Probe.address, Probe.src, Probe.offset, State.readReg64,
      Arm64.RegFile.read, BitVec.add_assoc] at r₀ r₁ r₂ r₃ r₄ r₅ <;>
    simp (config := {decide := true}) [Probe.scan, Probe.address, Probe.src, Probe.offset,
      BlsG1Double.ARM64.testPair, addImm, runDecoded, Words.orReduce, readWords,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide,
      Arm64.execLdp, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, BitVec.add_assoc,
      BitVec.or_assoc, addWithCarry64_add, r₀, r₁, r₂, r₃, r₄, r₅]

theorem Probe.zero_result (probe : Probe) (s : State) (dst : BitVec 5) (valid : dst ≠ 31#5)
    (read : Reads s.mem (probe.address s)) :
    (runDecoded (probe.scan ++ isZero .x9 (.gpr dst)) s).readReg64 (.gpr dst) =
      boolWord ((readWords s.mem (probe.address s)).value == 0) := by
  rw [run_append,zero_register _ _ _ valid,probe.scan_effect s read]
  exact congrArg boolWord (BlsG1Add.zero_reduce _)

theorem p_infinity (s : State) (read : Reads s.mem (Probe.input.address s)) :
    (runDecoded pInfinity s).readReg64 .x21 =
      boolWord ((readWords s.mem (Probe.input.address s)).value == 0) :=
  Probe.input.zero_result s 21#5 (by decide) read

private theorem nonzero_register (s : State) :
    (runDecoded [BlsG1Add.ARM64.compare .x9,.condSelect .W64 .CSINC .x22 .xzr .xzr .EQ]
      s).readReg64 .x22 = boolWord (s.readReg64 .x9 != 0#64) := by
  have flag : (Arm64.AddWithCarry64 (s.readReg64 .x9) 18446744073709551615#64 true).2.z =
      (s.readReg64 .x9 == 0#64) := by
    have same : BitVec.setWidth 64 (1#65 + (18446744073709551615#65 +
        BitVec.setWidth 65 (s.readReg64 .x9))) = s.readReg64 .x9 := by bv_kernel
    simp [Arm64.AddWithCarry64,same]
  simp (config := {decide := true}) [BlsG1Add.ARM64.compare,boolWord,runDecoded,Arm64.execInstWithSvc,
    Arm64.execCondSelect,Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.ConditionHolds,State.readReg64,
    State.readReg,State.writeReg,State.writeReg64,State.setPState,State.advancePC,
    Arm64.RegFile.read,Arm64.RegFile.write] at flag ⊢
  rw [flag]
  split <;> simp_all

theorem t_nonzero (s : State) (read : Reads s.mem (Probe.product.address s)) :
    (runDecoded tFinite s).readReg64 .x22 =
      boolWord ((readWords s.mem (Probe.product.address s)).value != 0) := by
  change (runDecoded (Probe.product.scan ++
    [BlsG1Add.ARM64.compare .x9,.condSelect .W64 .CSINC .x22 .xzr .xzr .EQ]) s).readReg64 .x22 = _
  rw [run_append,nonzero_register,Probe.product.scan_effect s read]
  have bit := BlsG1Add.zero_reduce (readWords s.mem (Probe.product.address s))
  exact congrArg boolWord (congrArg Bool.not bit)

def xScan : List Instr :=
  [addImm .x13 .sp 288,addImm .x14 .sp 240,.moveWide .W64 .MOVZ .x15 0#16 0] ++
    (List.replicate 3 BlsG1Add.ARM64.equalityPair).flatten

private theorem x_scan (s : State) (a : Reads s.mem (s.sp+288#64)) (b : Reads s.mem (s.sp+240#64)) :
    (runDecoded xScan s).readReg64 .x15 =
      (BlsG1Add.xorWords (readWords s.mem (s.sp+288#64)) (readWords s.mem (s.sp+240#64))).orReduce := by
  have a₀ := a 0
  have a₁ := a 1
  have a₂ := a 2
  have a₃ := a 3
  have a₄ := a 4
  have a₅ := a 5
  have b₀ := b 0
  have b₁ := b 1
  have b₂ := b 2
  have b₃ := b 3
  have b₄ := b 4
  have b₅ := b 5
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read,BitVec.add_assoc] at a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅
  simp (config := {decide := true}) [xScan,BlsG1Add.ARM64.equalityPair,BlsG1Add.ARM64.loadPair,
    addImm,BlsG1Add.ARM64.logic,runDecoded,BlsG1Add.xorWords,Words.orReduce,readWords,
    Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.execMoveWide,Arm64.execLdp,
    Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,State.readReg,
    State.readReg64,State.writeReg,State.writeReg64,State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,
    Arm64.Memory.readSized,BitVec.add_assoc,BitVec.or_assoc,addWithCarry64_add,
    a₀,a₁,a₂,a₃,a₄,a₅,b₀,b₁,b₂,b₃,b₄,b₅]

theorem x_equality (s : State) (a : Reads s.mem (s.sp+288#64)) (b : Reads s.mem (s.sp+240#64)) :
    (runDecoded (xScan ++ isZero .x15 .x9) s).readReg64 .x9 =
      boolWord ((readWords s.mem (s.sp+288#64)).value == (readWords s.mem (s.sp+240#64)).value) := by
  rw [run_append,zero_register _ _ 9#5 (by decide),x_scan s a b]
  exact congrArg boolWord (BlsG1Add.equality_reduce _ _)

end Crypto.BlsG1InSubgroup.ARM64
