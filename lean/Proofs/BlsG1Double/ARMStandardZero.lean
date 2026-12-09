import Proofs.BlsG1Double.ARMStandardEntry
import Proofs.BlsFpMul.ARMCorrections

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG1Double.Standard.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)

def scanCode : List Instr :=
  [addImm .x12 .x20 96, .moveWide .W64 .MOVZ .x9 0#16 0] ++ (List.replicate 3 testPair).flatten

def compare : Instr := .addSubImm .W64 .SUBS .xzr .x9 0#12 false

theorem zero_test_split : zeroTest = scanCode ++ [compare] := rfl

def scanned (s : State) := runDecoded scanCode s

structure ScanFacts (s : State) : Prop where
  reduced : (scanned s).readReg64 .x9 = (readWords s.mem (s.readReg64 .x20 + 96#64)).orReduce
  memory : (scanned s).mem = s.mem
  stack : (scanned s).sp = s.sp
  output : (scanned s).readReg64 .x19 = s.readReg64 .x19
  input : (scanned s).readReg64 .x20 = s.readReg64 .x20
  status : (scanned s).status = s.status
  pc : (scanned s).pc = s.pc + 44#64

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem scan_effect (s : State) (source : TableReads s.mem (s.readReg64 .x20 + 96#64)) : ScanFacts s := by
  have a := source.first
  have b := source.second
  have c := source.third
  have d := source.fourth
  have e := source.fifth
  have f := source.sixth
  simp (config := {decide := true}) only [State.readReg64, Arm64.Reg.x20, Arm64.RegFile.read,
    BitVec.reduceBEq, if_false, BitVec.add_assoc, BitVec.reduceAdd] at a b c d e f
  constructor <;>
    simp (config := {decide := true}) [scanned, scanCode, testPair, addImm, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide, Arm64.execLdp, Arm64.execLogicalShift,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.readSized, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x19, Arm64.Reg.x20,
      readWords, Words.orReduce, addWithCarry64_add, BitVec.add_assoc, BitVec.or_assoc, a, b, c, d, e, f]

private theorem zero_cmp (w : BitVec 64) :
    (Arm64.evalAddSub .W64 .SUBS w 0).2.map Arm64.PState.z = some (w == 0#64) := by
  have same : BitVec.setWidth 64 (1#65 + (18446744073709551615#65 + BitVec.setWidth 65 w)) = w := by
    bv_kernel
  simp [Arm64.evalAddSub, Arm64.AddWithCarry64, same]

private theorem zero_reduce (w : Words) : w.orReduce = 0 ↔ w.value = 0 := by
  have orZero (a b : BitVec 64) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := BitVec.or_eq_zero_iff
  simp only [Words.orReduce, orZero, and_assoc]
  simp only [← BitVec.toNat_inj]
  change (w.w0.toNat = 0 ∧ w.w1.toNat = 0 ∧ w.w2.toNat = 0 ∧ w.w3.toNat = 0 ∧
    w.w4.toNat = 0 ∧ w.w5.toNat = 0) ↔ w.value = 0
  simp only [Words.value, Crypto.X25519.Add.B, Nat.reducePow]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    simp [h0, h1, h2, h3, h4, h5]
  · intro h
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem compared_zero (s : State) (source : TableReads s.mem (s.readReg64 .x20 + 96#64)) :
    (runDecoded zeroTest s).pstate.z = ((readWords s.mem (s.readReg64 .x20 + 96#64)).value == 0) := by
  have scan := (scan_effect s source).reduced
  have z (w : Words) : (w.orReduce == 0#64) = (w.value == 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact zero_reduce w
  rw [zero_test_split, run_append]
  change (Crypto.ChaCha20.ARM64.execute compare (scanned s)).pstate.z = _
  have compareFlag (t : State) :
      (Crypto.ChaCha20.ARM64.execute compare t).pstate.z = (t.readReg64 .x9 == 0#64) := by
    have h := zero_cmp (t.readReg64 .x9)
    change some (Arm64.AddWithCarry64 (t.readReg64 .x9) 18446744073709551615#64 true).2.z = _ at h
    change (Arm64.AddWithCarry64 (t.readReg64 .x9) 18446744073709551615#64 true).2.z = _
    exact Option.some.inj h
  rw [compareFlag, scan, z]

structure Zeroed (s t : State) : Prop where
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  output : t.readReg64 .x19 = s.readReg64 .x19
  input : t.readReg64 .x20 = s.readReg64 .x20
  status : t.status = s.status
  pc : t.pc = s.pc + 48#64
  zero : t.pstate.z = ((readWords s.mem (s.readReg64 .x20 + 96#64)).value == 0)

theorem zero_effect (s : State) (source : TableReads s.mem (s.readReg64 .x20 + 96#64)) :
    Zeroed s (runDecoded zeroTest s) := by
  have scannedFacts := scan_effect s source
  have flags := compared_zero s source
  have step (t : State) :
      (execute compare t).mem = t.mem ∧ (execute compare t).sp = t.sp ∧
      (execute compare t).readReg64 .x19 = t.readReg64 .x19 ∧
      (execute compare t).readReg64 .x20 = t.readReg64 .x20 ∧
      (execute compare t).status = t.status ∧ (execute compare t).pc = t.pc+4#64 := by
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have same : runDecoded zeroTest s = execute compare (scanned s) := by
    rw [zero_test_split, run_append]; rfl
  obtain ⟨memory, stack, output, input, status, pc⟩ := step (scanned s)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, flags⟩
  · rw [same, memory, scannedFacts.memory]
  · rw [same, stack, scannedFacts.stack]
  · rw [same, output, scannedFacts.output]
  · rw [same, input, scannedFacts.input]
  · rw [same, status, scannedFacts.status]
  · rw [same, pc, scannedFacts.pc, BitVec.add_assoc]; rfl

end Crypto.BlsG1Double.Standard.ARM64
