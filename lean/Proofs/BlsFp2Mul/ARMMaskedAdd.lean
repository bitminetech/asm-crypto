import Proofs.BlsFp2Mul.ARMStackWide

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append adds addWithCarry64_word)
open Crypto.Kzg.FrMul (addWords)
open Crypto.Kzg.FrMul.ARM64 (adcs)
open Crypto.BlsFpMul.ARM64 (pstate_write pstate_after_advance pstate_after_set)

def maskSquared : List Arm64.Instr :=
  [.condSelect .W64 .CSINV .x22 .xzr .xzr .CS,
   .adr false .x1 (BitVec.ofNat 64 (arm64ModulusSquaredOffset - 859*4))]

def andMask (d : Arm64.Reg) : Arm64.Instr :=
  .logicalShift .W64 .AND d d .x22 .LSL 0

def addMaskedPair (i : Nat) : List Arm64.Instr :=
  let lo := lane (2*i)
  let hi := lane (2*i+1)
  [ldp .x3 .x4 .x1 (16*i), andMask .x3, andMask .x4,
    if i == 0 then adds lo lo .x3 else adcs lo lo .x3, adcs hi hi .x4]

def addMaskedSquared : List Arm64.Instr := indices.flatMap addMaskedPair

set_option maxRecDepth 33000 in
set_option maxHeartbeats 20000000 in
theorem exact_masked_add : window 858 860 = maskSquared ∧ window 860 890 = addMaskedSquared := by
  decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 16000000 in
theorem mask_squared (s : Arm64.State) :
    let out := runDecoded maskSquared s
    out.readReg64 .x22 = (if !s.pstate.c then BitVec.allOnes 64 else 0) ∧
    out.readReg64 .x1 = s.pc + BitVec.ofNat 64 (arm64ModulusSquaredOffset - 858*4) ∧
    wideWords out 0 = wideWords s 0 ∧ Stable s out := by
  cases c : s.pstate.c <;>
    refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [maskSquared, runDecoded, Arm64.execInstWithSvc, Arm64.execCondSelect,
      Arm64.ConditionHolds, Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64,
      c, BitVec.add_assoc, wideWords, wideRegisters, arm64ModulusSquaredOffset, Arm64.Reg.x0,
      Arm64.Reg.x1, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
      Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17, Arm64.Reg.x19, Arm64.Reg.x20,
      Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x27, Arm64.Reg.lr]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 32000000 in
theorem add_masked (s : Arm64.State) (borrow : Bool)
    (mask : s.readReg64 .x22 = (if borrow then BitVec.allOnes 64 else 0))
    (grant : ReadWords s.mem (s.readReg64 .x1) 12) :
    let out := runDecoded addMaskedSquared s
    wideWords out 0 = (addWords (wideWords s 0)
        (maskCorrection borrow (readWords s.mem (s.readReg64 .x1) 12)) false).1 ∧ Stable s out := by
  have result (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).1
  have cf (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).2
  have h0 := grant 0 (by decide)
  have h1 := grant 1 (by decide)
  have h2 := grant 2 (by decide)
  have h3 := grant 3 (by decide)
  have h4 := grant 4 (by decide)
  have h5 := grant 5 (by decide)
  have h6 := grant 6 (by decide)
  have h7 := grant 7 (by decide)
  have h8 := grant 8 (by decide)
  have h9 := grant 9 (by decide)
  have h10 := grant 10 (by decide)
  have h11 := grant 11 (by decide)
  simp [Arm64.Reg.x1] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  simp only [Arm64.Reg.x22] at mask
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [addMaskedSquared, addMaskedPair, addWords, maskCorrection,
      andMask, indices, lane, wideRegisters, wideWords, readWords, range_twelve, ldp, adds, adcs, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.execAddSubCarry,
      Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.execLogicalShift, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64,
      pstate_write, pstate_after_advance, pstate_after_set, result, cf, mask,
      BitVec.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
      Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17,
      Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x27, Arm64.Reg.lr]

end Crypto.BlsFp2Mul.ARM64
