import Proofs.BlsG2Double.ARMEntry
import Proofs.BlsG2Double.Output

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG2Double.ARM64

open Arm64 (State Instr)
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)

def scanCode : List Instr :=
  [addImm .x12 .x20 192, .moveWide .W64 .MOVZ .x9 0#16 0] ++ (List.replicate 6 testPair).flatten

def compare : Instr := .addSubImm .W64 .SUBS .xzr .x9 0#12 false

theorem zero_test_split : zeroTest = scanCode ++ [compare] := rfl

def scanned (s : State) := runDecoded scanCode s

def ZeroReads (s : State) : Prop :=
  ∀ i : Fin 12, s.mem.canRead (s.readReg64 .x20 + 192#64 + BitVec.ofNat 64 ((8 : Nat) * i.val)) 8 = true

def zeroOr (s : State) : Word :=
  let z := readFp2 s.mem (s.readReg64 .x20 + 192#64)
  z.c0.orReduce ||| z.c1.orReduce

structure ScanFacts (s : State) : Prop where
  reduced : (scanned s).readReg64 .x9 = zeroOr s
  memory : (scanned s).mem = s.mem
  stack : (scanned s).sp = s.sp
  output : (scanned s).readReg64 .x19 = s.readReg64 .x19
  input : (scanned s).readReg64 .x20 = s.readReg64 .x20
  status : (scanned s).status = s.status
  pc : (scanned s).pc = s.pc + 80#64

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem scan_effect (s : State) (source : ZeroReads s) : ScanFacts s := by
  have a := source 0
  have b := source 1
  have c := source 2
  have d := source 3
  have e := source 4
  have f := source 5
  have g := source 6
  have h := source 7
  have i := source 8
  have j := source 9
  have k := source 10
  have l := source 11
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 0#64) 8 = true at a
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 8#64) 8 = true at b
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 16#64) 8 = true at c
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 24#64) 8 = true at d
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 32#64) 8 = true at e
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 40#64) 8 = true at f
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 48#64) 8 = true at g
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 56#64) 8 = true at h
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 64#64) 8 = true at i
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 72#64) 8 = true at j
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 80#64) 8 = true at k
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 88#64) 8 = true at l
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at a b c d e f g h i j k l
  constructor <;>
    simp (config := {decide := true}) [scanned, scanCode, testPair, addImm, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide, Arm64.execLdp, Arm64.execLogicalShift,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.readSized, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x19, Arm64.Reg.x20,
      zeroOr, readFp2, readWords, Words.orReduce, addWithCarry64_add, BitVec.add_assoc, BitVec.or_assoc,
      a, b, c, d, e, f, g, h, i, j, k, l]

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

theorem compared_zero (s : State) (source : ZeroReads s) :
    (runDecoded zeroTest s).pstate.z = zeroPair (readFp2 s.mem (s.readReg64 .x20 + 192#64)).values := by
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
  rw [compareFlag, scan, zeroOr]
  rw [show ∀ a b : Word, ((a ||| b) == 0#64) = ((a == 0#64) && (b == 0#64)) by
    intro a b
    rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, BitVec.or_eq_zero_iff]]
  rw [z, z]
  rfl

structure Zeroed (s t : State) : Prop where
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  output : t.readReg64 .x19 = s.readReg64 .x19
  input : t.readReg64 .x20 = s.readReg64 .x20
  status : t.status = s.status
  pc : t.pc = s.pc + 84#64
  zero : t.pstate.z = zeroPair (readFp2 s.mem (s.readReg64 .x20 + 192#64)).values

theorem zero_effect (s : State) (source : ZeroReads s) :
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

end Crypto.BlsG2Double.ARM64
