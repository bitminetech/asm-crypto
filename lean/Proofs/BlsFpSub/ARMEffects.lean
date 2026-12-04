import Proofs.BlsFpSub.ARMCode
import Proofs.BlsFpSub.Limbs
import Proofs.BlsFpNeg.ARM64Serial

namespace Crypto.BlsFpSub.ARM64

open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words subLimbs)
open Crypto.BlsFpNeg.ARM64 (inputWords outputWords readWords writeWords nthWord armSubWord loadConstants_effect)
open Crypto.X25519.Add.ARM64 (Frame)
open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Curve25519Sub (subWord)
open Crypto.Poly1305 (addWord)
open Crypto.Poly1305.ARM64 (addWithCarry64_word)

abbrev Reads (m : Arm64.Memory) (p : Word) :=
  ∀ i : Fin 6, m.canRead (p + BitVec.ofNat 64 (i.val * 8)) 8 = true

abbrev Writes (m : Arm64.Memory) (p : Word) :=
  ∀ i : Fin 6, m.canWrite (p + BitVec.ofNat 64 (i.val * 8)) 8 = true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8500000 in
theorem inputs_effect (s : Arm64.State) (left : Reads s.mem (s.readReg64 .x1))
    (right : Reads s.mem (s.readReg64 .x2)) :
    let out := runDecoded inputs s
    Frame s out ∧ inputWords out = readWords s.mem (s.readReg64 .x1) ∧
      outputWords out = readWords s.mem (s.readReg64 .x2) ∧ out.pc = s.pc + 24 := by
  have a0 := left 0
  have a1 := left 1
  have a2 := left 2
  have a3 := left 3
  have a4 := left 4
  have a5 := left 5
  have b0 := right 0
  have b1 := right 1
  have b2 := right 2
  have b3 := right 3
  have b4 := right 4
  have b5 := right 5
  simp (config := {decide := true}) [Arm64.Reg.x1, Arm64.Reg.x2] at a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [inputs, runDecoded, inputWords, outputWords, readWords, Arm64.execInstWithSvc,
      Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode, Arm64.State.writeReg, Arm64.Memory.readSized, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2,
      Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9,
      Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.lr,
      BitVec.add_assoc, a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5]

private theorem sub_value (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) carry).1 = (subWord a b (!carry)).1 :=
  (armSubWord a b carry).1

private theorem sub_flag (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) carry).2.c = !(subWord a b (!carry)).2 :=
  (armSubWord a b carry).2

private theorem borrow_mask (borrow : Bool) :
    (Arm64.AddWithCarry64 0#64 18446744073709551615#64 (!borrow)).1 =
      if borrow then 18446744073709551615#64 else 0#64 := by cases borrow <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8500000 in
theorem differences_effect (s : Arm64.State) :
    let diff := subLimbs (inputWords s) (outputWords s)
    let out := runDecoded differences s
    Frame s out ∧ inputWords out = diff.1 ∧
      out.readReg64 .x15 = (if diff.2 then 18446744073709551615#64 else 0#64) ∧ out.pc = s.pc + 28 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [differences, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
      Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg,
      Arm64.State.writeReg, trace_read_write_reg64, inputWords, outputWords, subLimbs, Arm64.Reg.x0,
      Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9,
      Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.lr,
      borrow_mask, sub_value, sub_flag, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem constants_effect (s : Arm64.State) (readable : Reads s.mem (s.readReg64 .x16)) :
    let out := runDecoded constants s
    Frame s out ∧ outputWords out = readWords s.mem (s.readReg64 .x16) ∧
      inputWords out = inputWords s ∧ out.readReg64 .x15 = s.readReg64 .x15 :=
  loadConstants_effect s readable

set_option maxRecDepth 8192 in
theorem mask_effect (s : Arm64.State) :
    let out := runDecoded mask s
    Frame s out ∧ inputWords out = inputWords s ∧
      outputWords out = (outputWords s).mask (s.readReg64 .x15) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [mask, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
      trace_read_write_reg64, inputWords, outputWords, Words.mask, Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4,
      Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10,
      Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.lr]

private theorem add_value (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a b carry).1 = (addWord a b carry).1 := (addWithCarry64_word a b carry).1

private theorem add_flag (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a b carry).2.c = (addWord a b carry).2 := (addWithCarry64_word a b carry).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8500000 in
theorem correction_effect (s : Arm64.State) :
    let out := runDecoded correction s
    Frame s out ∧ inputWords out = (addLimbs (inputWords s) (outputWords s)).1 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp (config := {decide := true}) [correction, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
      Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
      trace_read_write_reg64, inputWords, outputWords, addLimbs, Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4,
      Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
      Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.lr, add_value, add_flag]

end Crypto.BlsFpSub.ARM64
