import Proofs.BlsFp2Mul.ARMCode
import Proofs.BlsFpMul.ARMCorrections

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Poly1305 (Word mulWords)
open Crypto.Poly1305.ARM64 (adc adds mul mulHigh addWithCarry64_word)
open Crypto.X25519.Mul.ARM64 (low_product high_product)
open Crypto.Kzg.FrMul (addWords lowProducts highProducts)
open Crypto.Kzg.FrMul.ARM64 (adcs load)
open Crypto.BlsFpMul.ARM64 (TableReads pstate_write pstate_after_advance pstate_after_set)

def wideWords (s : Arm64.State) (start : Nat) : List Word :=
  (wideRegisters.drop start).map s.readReg64

def tableWords (s : Arm64.State) : List Word :=
  let table := s.readReg64 .x27
  [s.mem.read64 table, s.mem.read64 (table + 8#64), s.mem.read64 (table + 16#64),
   s.mem.read64 (table + 24#64), s.mem.read64 (table + 32#64), s.mem.read64 (table + 40#64)]

def factorCode (index : Nat) : List Arm64.Instr :=
  [load .x22 .x27 48, mul .x22 (lane index) .x22]

theorem pass_parts (i : Nat) : redcPass i =
    factorCode i ++ partialCorrection false i ++ partialCorrection true (i + 1) := rfl

structure Corrected (s t : Arm64.State) : Prop where
  memory : t.mem = s.mem
  status : t.status = s.status
  table : t.readReg64 .x27 = s.readReg64 .x27
  factor : t.readReg64 .x22 = s.readReg64 .x22
  stack : t.sp = s.sp
  destination : t.readReg64 .x0 = s.readReg64 .x0
  link : t.readReg64 .lr = s.readReg64 .lr

def correctionWords (s : Arm64.State) (high : Bool) (first : Nat) : List Word :=
  let table := tableWords s
  let q := s.readReg64 .x22
  (if high then highProducts table q else lowProducts table q) ++ List.replicate (6 - first) 0

/- The same six in-image table loads feed either the low or high addition;
the suffix only propagates carries through the unused upper registers. -/
set_option maxRecDepth 22000 in
set_option maxHeartbeats 26000000 in
theorem partial_effect (s : Arm64.State) (high : Bool) (first : Nat) (range : first ≤ 6)
    (readable : TableReads s.mem (s.readReg64 .x27)) :
    let out := runDecoded (partialCorrection high first) s
    wideWords out first = (addWords (wideWords s first) (correctionWords s high first) false).1 ∧
      Corrected s out := by
  have h0 := readable.first
  have h1 := readable.second
  have h2 := readable.third
  have h3 := readable.fourth
  have h4 := readable.fifth
  have h5 := readable.sixth
  simp only [Arm64.Reg.x27] at h0 h1 h2 h3 h4 h5
  have comm (a b : Word) : mulWords a b = mulWords b a := by simp [mulWords, Nat.mul_comm]
  have result (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).1
  have cf (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).2
  interval_cases first <;> cases high <;>
    refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [partialCorrection, propagate, lane, wideRegisters,
      List.flatMap_cons, List.flatMap_nil, runDecoded, wideWords, correctionWords, tableWords, addWords, lowProducts, highProducts, load,
      Arm64.execInstWithSvc, Arm64.execLdr, Arm64.checkRegSPAligned, Arm64.checkAddrSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.execDataProc3,
      Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
      Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64, pstate_write,
      pstate_after_advance, pstate_after_set, mul, mulHigh, adds, adcs, adc, result, cf,
      low_product, high_product, Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
      Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17, Arm64.Reg.x19,
      Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x27, Arm64.Reg.lr,
      h0, h1, h2, h3, h4, h5, comm]

end Crypto.BlsFp2Mul.ARM64
