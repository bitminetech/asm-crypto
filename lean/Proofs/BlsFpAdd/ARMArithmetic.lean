import Proofs.BlsFpAdd.Limbs
import Proofs.BlsFpNeg.ARM64Serial

namespace Crypto.BlsFpAdd.ARM64

open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words subLimbs)
open Crypto.BlsFpNeg.ARM64 (inputWords outputWords armSubWord)
open Crypto.BlsFpSub (addLimbs)
open Crypto.X25519.Add.ARM64 (Frame)
open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Curve25519Sub (subWord)
open Crypto.Poly1305 (addWord)
open Crypto.Poly1305.ARM64 (addWithCarry64_word)

def additions : List Arm64.Instr :=
  [.addSubShift .W64 .ADDS .x3 .x3 .x9 .LSL 0,
   .addSubCarry .W64 .ADDS .x4 .x4 .x10,
   .addSubCarry .W64 .ADDS .x5 .x5 .x11,
   .addSubCarry .W64 .ADDS .x6 .x6 .x12,
   .addSubCarry .W64 .ADDS .x7 .x7 .x13,
   .addSubCarry .W64 .ADDS .x8 .x8 .x14,
   .addSubCarry .W64 .ADD .x15 .xzr .xzr]

def reduce : List Arm64.Instr :=
  [.addSubShift .W64 .SUBS .x9 .x3 .x9 .LSL 0,
   .addSubCarry .W64 .SUBS .x10 .x4 .x10,
   .addSubCarry .W64 .SUBS .x11 .x5 .x11,
   .addSubCarry .W64 .SUBS .x12 .x6 .x12,
   .addSubCarry .W64 .SUBS .x13 .x7 .x13,
   .addSubCarry .W64 .SUBS .x14 .x8 .x14,
   .addSubCarry .W64 .SUBS .xzr .x15 .xzr]

def select : List Arm64.Instr :=
  [.condSelect .W64 .CSEL .x3 .x9 .x3 .CS,
   .condSelect .W64 .CSEL .x4 .x10 .x4 .CS,
   .condSelect .W64 .CSEL .x5 .x11 .x5 .CS,
   .condSelect .W64 .CSEL .x6 .x12 .x6 .CS,
   .condSelect .W64 .CSEL .x7 .x13 .x7 .CS,
   .condSelect .W64 .CSEL .x8 .x14 .x8 .CS]

private theorem add_value (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a b carry).1 = (addWord a b carry).1 := (addWithCarry64_word a b carry).1

private theorem add_carry (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a b carry).2.c = (addWord a b carry).2 := (addWithCarry64_word a b carry).2

private theorem carry_bits (carry : Bool) :
    (addWord 0#64 0#64 carry).1 = BitVec.ofNat 64 carry.toNat := by cases carry <;> decide

private theorem sub_value (a b : Word) (noBorrow : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) noBorrow).1 = (subWord a b (!noBorrow)).1 :=
  (armSubWord a b noBorrow).1

private theorem sub_carry (a b : Word) (noBorrow : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) noBorrow).2.c = !(subWord a b (!noBorrow)).2 :=
  (armSubWord a b noBorrow).2

private theorem sub_high (carry noBorrow : Bool) :
    (Arm64.AddWithCarry64 (BitVec.ofNat 64 carry.toNat) 18446744073709551615#64 noBorrow).2.c =
      decide ((!noBorrow).toNat ≤ carry.toNat) := by cases carry <;> cases noBorrow <;> decide

private theorem write_pstate (s : Arm64.State) (r : Arm64.Reg) (v : Word) :
    (s.writeReg64 r v).pstate = s.pstate := by cases r <;> rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem add_effect (s : Arm64.State) :
    let out := runDecoded additions s
    let sum := addLimbs (inputWords s) (outputWords s)
    Frame s out ∧ inputWords out = sum.1 ∧ out.readReg64 .x15 = BitVec.ofNat 64 sum.2.toNat ∧
      out.pc = s.pc + 28#64 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [additions, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
    Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg,
    Arm64.State.writeReg, trace_read_write_reg64, inputWords, outputWords, addLimbs, Arm64.Reg.x0, Arm64.Reg.lr, Arm64.Reg.x3,
    Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9,
    Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15,
    carry_bits, add_value, add_carry, BitVec.add_assoc]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem reduce_effect (s : Arm64.State) (carry : Bool)
    (high : s.readReg64 .x15 = BitVec.ofNat 64 carry.toNat) :
    let out := runDecoded reduce s
    let sub := subLimbs (inputWords s) (outputWords s)
    Frame s out ∧ inputWords out = inputWords s ∧ outputWords out = sub.1 ∧
      out.pstate.c = decide (sub.2.toNat ≤ carry.toNat) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [reduce, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
    Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg,
    Arm64.State.writeReg, trace_read_write_reg64, inputWords, outputWords, subLimbs, Arm64.Reg.x0, Arm64.Reg.lr, Arm64.Reg.x3,
    Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9,
    Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15,
    high, sub_high, sub_value, sub_carry, BitVec.add_assoc]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem select_effect (s : Arm64.State) :
    let out := runDecoded select s
    Frame s out ∧ inputWords out = (if s.pstate.c then outputWords s else inputWords s) := by
  cases c : s.pstate.c <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp (config := {decide := true}) [select, runDecoded, Arm64.execInstWithSvc, Arm64.execCondSelect,
      Arm64.ConditionHolds, Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64,
      inputWords, outputWords, Arm64.Reg.x0, Arm64.Reg.lr, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
      Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
      Arm64.Reg.x13, Arm64.Reg.x14, write_pstate, c, BitVec.add_assoc]

end Crypto.BlsFpAdd.ARM64
