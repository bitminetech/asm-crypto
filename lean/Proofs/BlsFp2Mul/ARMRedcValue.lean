import Proofs.BlsFp2Mul.ARMRedcPass
import Proofs.BlsFp2Mul.ReductionCarry
import Proofs.BlsFpMul.Words

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append mul)
open Crypto.X25519.Mul.ARM64 (low_product)
open Crypto.Kzg.FrMul (pack addWords)
open Crypto.Kzg.FrMul.ARM64 (load)
open Crypto.BlsFpMul (wordRadix negInverse correctionWord correction_word_value)
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.BlsFpNeg (modulus)

structure Stable (s t : Arm64.State) : Prop where
  memory : t.mem = s.mem
  status : t.status = s.status
  table : t.readReg64 .x27 = s.readReg64 .x27
  stack : t.sp = s.sp
  destination : t.readReg64 .x0 = s.readReg64 .x0
  link : t.readReg64 .lr = s.readReg64 .lr

theorem Stable.trans {s t u : Arm64.State} (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨b.memory.trans a.memory, b.status.trans a.status, b.table.trans a.table,
   b.stack.trans a.stack, b.destination.trans a.destination, b.link.trans a.link⟩

def Corrected.stable {s t : Arm64.State} (a : Corrected s t) : Stable s t :=
  ⟨a.memory, a.status, a.table, a.stack, a.destination, a.link⟩

private theorem wide_length (s : Arm64.State) (i : Nat) : (wideWords s i).length = 12 - i := by
  simp [wideWords, wideRegisters]

private theorem wide_drop (s : Arm64.State) (i : Nat) :
    wideWords s (i + 1) = (wideWords s i).drop 1 := by
  simp [wideWords, List.drop_drop, Nat.add_comm]

private theorem wide_cons (s : Arm64.State) (i : Nat) (limit : i < 6) :
    wideWords s i = s.readReg64 (lane i) :: wideWords s (i + 1) := by
  interval_cases i <;> rfl

private theorem table_length (s : Arm64.State) : (tableWords s).length = 6 := rfl

structure Constants (s : Arm64.State) : Prop where
  readable : TableReads s.mem (s.readReg64 .x27)
  inverseRead : s.mem.canRead (s.readReg64 .x27 + 48#64) 8 = true
  inverse : s.mem.read64 (s.readReg64 .x27 + 48#64) = BitVec.ofNat 64 negInverse
  modulusValue : pack (tableWords s) = modulus

theorem Stable.constants {s t : Arm64.State} (f : Stable s t) (c : Constants s) : Constants t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [f.memory, f.table]; exact c.readable
  · rw [f.memory, f.table]; exact c.inverseRead
  · rw [f.memory, f.table]; exact c.inverse
  · simpa only [tableWords, f.memory, f.table] using c.modulusValue

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem factor_effect (s : Arm64.State) (i : Nat) (within : i < 6)
    (read : s.mem.canRead (s.readReg64 .x27 + 48#64) 8 = true) :
    let out := runDecoded (factorCode i) s
    out.readReg64 .x22 = s.readReg64 (lane i) * s.mem.read64 (s.readReg64 .x27 + 48#64) ∧
      wideWords out i = wideWords s i ∧ Stable s out := by
  simp only [Arm64.Reg.x27] at read
  interval_cases i <;>
    refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [factorCode, wideWords, wideRegisters, lane, load, mul,
      runDecoded, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execDataProc3, Arm64.checkRegSPAligned,
      Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized,
      Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64, read, Arm64.Reg.x0, Arm64.Reg.x9,
      Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16,
      Arm64.Reg.x17, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x27, Arm64.Reg.lr]

attribute [local irreducible] runDecoded

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
theorem pass_value (s : Arm64.State) (i : Nat) (within : i < 6) (constants : Constants s)
    (bound : pack (wideWords s i) + correctionWord (pack (wideWords s i)) * modulus < wordRadix ^ (12 - i)) :
    let out := runDecoded (redcPass i) s
    pack (wideWords out (i + 1)) = redcStep (pack (wideWords s i)) ∧ Stable s out := by
  let seeded := runDecoded (factorCode i) s
  let lower := runDecoded (partialCorrection false i) seeded
  let upper := runDecoded (partialCorrection true (i + 1)) lower
  let q := seeded.readReg64 .x22
  obtain ⟨word, untouched, startFrame⟩ := factor_effect s i within constants.inverseRead
  have numeric : q.toNat = correctionWord (pack (wideWords s i)) := by
    change (seeded.readReg64 .x22).toNat = _
    rw [word, constants.inverse, wide_cons s i within]
    exact correction_word_value _ _
  have start := startFrame.constants constants
  obtain ⟨lowValue, lowFrame⟩ := partial_effect seeded false i (by omega) start.readable
  have middleFrame := lowFrame.stable
  have middle := middleFrame.constants start
  obtain ⟨highValue, highFrame⟩ := partial_effect lower true (i + 1) (by omega) middle.readable
  have seededMem : seeded.mem = s.mem := startFrame.memory
  have seededTable : seeded.readReg64 .x27 = s.readReg64 .x27 := startFrame.table
  have lowerMem : lower.mem = seeded.mem := middleFrame.memory
  have lowerTable : lower.readReg64 .x27 = seeded.readReg64 .x27 := middleFrame.table
  have lowerFactor : lower.readReg64 .x22 = seeded.readReg64 .x22 := lowFrame.factor
  have tableLow : tableWords seeded = tableWords s := by
    simp only [tableWords, seededMem, seededTable]
  have tableHigh : tableWords lower = tableWords s := by
    simp only [tableWords, lowerMem, lowerTable, seededMem, seededTable]
  have lo : wideWords lower i =
      (addWords (wideWords s i) (Crypto.Kzg.FrMul.lowProducts (tableWords s) q ++
        List.replicate ((wideWords s i).length - (tableWords s).length) 0) false).1 := by
    rw [lowValue, untouched]
    simp only [correctionWords, tableLow, q, wide_length, table_length, Bool.false_eq_true, if_false]
    rw [show 12 - i - 6 = 6 - i by omega]
  have hi : wideWords upper (i + 1) =
      (addWords (wideWords lower (i + 1)) (Crypto.Kzg.FrMul.highProducts (tableWords s) q ++
        List.replicate ((wideWords s i).length - 1 - (tableWords s).length) 0) false).1 := by
    rw [highValue]
    simp only [correctionWords, tableHigh, lowerFactor, q, wide_length, table_length, if_true]
    rw [show 12 - i - 1 - 6 = 6 - (i + 1) by omega]
  have computed := add_correction (wideWords s i) (tableWords s) q (by
    rw [wide_length, table_length]
    omega) numeric constants.modulusValue (by rwa [wide_length])
  change pack (wideWords (runDecoded (redcPass i) s) (i + 1)) = _ ∧ _
  rw [pass_parts, run_append, run_append]
  refine ⟨?_, (startFrame.trans middleFrame).trans highFrame.stable⟩
  change pack (wideWords upper (i + 1)) = _
  rw [hi, wide_drop lower i, lo]
  exact computed

end Crypto.BlsFp2Mul.ARM64
