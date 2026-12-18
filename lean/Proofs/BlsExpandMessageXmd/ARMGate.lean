import Proofs.BlsXmd.ARMFragments
import Proofs.BlsXmd.Capacity
import Proofs.ARM64.ImportedSchedule

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsExpandMessageXmd.ARM64

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported

open Crypto.BlsXmd hiding State
open Crypto.BlsXmd.ARM64 (outer addr Address fragment)
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents saveCode restoreCode)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted localInstruction)

def lengthGate : List Instr := [
  .ldr .W64 .X64 false .x24 (.Offset .x2 0),
  .moveWide .W64 .MOVZ .x9 8160 0,
  .addSubShift .W64 .SUBS .xzr .x24 .x9 .LSL 0,
  .bCond .HI 88]

def countsGate : List Instr := [
  .ldr .W64 .X64 false .x9 (.Offset .x0 16),
  .ldr .W64 .X64 false .x10 (.Offset .x1 16),
  .addSubShift .W64 .ADDS .x9 .x9 .x10 .LSL 0,
  .bCond .CS 104]

def fixedGate : List Instr := [
  .addSubImm .W64 .ADDS .x9 .x9 1 true, .bCond .CS 96]

def scratchGate : List Instr := [
  .ldr .W64 .X64 false .x10 (.Offset .x3 0),
  .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0,
  .bCond .CC 84]

def outputGate : List Instr := [
  .addSubImm .W64 .ADD .x9 .x24 24 false,
  .ldr .W64 .X64 false .x10 (.Offset .x4 0),
  .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0,
  .bCond .CC 68]

def lengthExit : List Instr := .moveWide .W64 .MOVZ .x0 11 0 :: restoreCode 96
def shortExit : List Instr := .moveWide .W64 .MOVZ .x0 1 0 :: restoreCode 96

theorem fragments :
    checkStraightLine (programAt outer) 0 (saveCode 96) = true ∧
    checkStraightLine (programAt outer) 28 lengthGate = true ∧
    checkStraightLine (programAt outer) 44 countsGate = true ∧
    checkStraightLine (programAt outer) 60 fixedGate = true ∧
    checkStraightLine (programAt outer) 68 scratchGate = true ∧
    checkStraightLine (programAt outer) 80 outputGate = true ∧
    Crypto.BlsXmd.ARM64.decodeAt outer 96 = some (.bl (-4416#64)) ∧
    checkStraightLine (programAt outer) 100 (restoreCode 96) = true ∧
    checkStraightLine (programAt outer) 128 lengthExit = true ∧
    checkStraightLine (programAt outer) 160 shortExit = true := by decide +kernel

theorem higher (a b : Word) :
    Arm64.ConditionHolds .HI (Arm64.AddWithCarry64 a (~~~b) true).2 = decide (b.toNat < a.toNat) := by
  have zero : (Arm64.AddWithCarry64 a (~~~b) true).2.z = (a-b == 0#64) :=
    congrArg (fun w => w == 0#64) (addWithCarry64_sub a b)
  rw [Arm64.ConditionHolds,carry64_sub_ge,zero]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.sub_eq_iff_eq_add]
  rw [← BitVec.toNat_inj]
  omega

theorem overflow (a b : Word) :
    (Arm64.AddWithCarry64 a b false).2.c = decide ((a+b).toNat < b.toNat) := by
  have lt : b.toNat + a.toNat < 2^65 := by have := a.isLt;have := b.isLt;omega
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).msb = _
  simp only [carry_right]
  simp only [BitVec.zero_add,BitVec.msb_eq_decide,BitVec.toNat_add,
    BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65),Nat.mod_eq_of_lt lt]
  rw [Nat.add_comm b.toNat a.toNat]

def len (s : State) := s.mem.read64 (s.readReg64 .x2)
def msg (s : State) := s.mem.read64 (s.readReg64 .x0 + 16#64)
def dst (s : State) := s.mem.read64 (s.readReg64 .x1 + 16#64)
def work (s : State) := s.mem.read64 (s.readReg64 .x3)
def outSize (s : State) := s.mem.read64 (s.readReg64 .x4)

def afterLength (s : State) :=
  (((s.writeReg64 .x24 (len s)).writeReg64 .x9 8160#64).setPState
    (Arm64.AddWithCarry64 (len s) (~~~8160#64) true).2).setPC
    (s.pc + if (len s).toNat > maxLength then 100#64 else 16#64)

def afterCounts (s : State) :=
  ((((s.writeReg64 .x9 (msg s)).writeReg64 .x10 (dst s)).writeReg64 .x9 (msg s + dst s)).setPState
    (Arm64.AddWithCarry64 (msg s) (dst s) false).2).setPC
    (s.pc + if (msg s + dst s).toNat < (dst s).toNat then 116#64 else 16#64)

def afterFixed (s : State) :=
  let v := s.readReg64 .x9
  ((s.writeReg64 .x9 (v+4096#64)).setPState (Arm64.AddWithCarry64 v 4096#64 false).2).setPC
    (s.pc + if (v+4096#64).toNat < 4096 then 100#64 else 8#64)

def afterScratch (s : State) :=
  let v := s.readReg64 .x9
  ((s.writeReg64 .x10 (work s)).setPState (Arm64.AddWithCarry64 (work s) (~~~v) true).2).setPC
    (s.pc + if (work s).toNat < v.toNat then 92#64 else 12#64)

def afterOutput (s : State) :=
  let v := s.readReg64 .x24 + 24#64
  (((s.writeReg64 .x9 v).writeReg64 .x10 (outSize s)).setPState
    (Arm64.AddWithCarry64 (outSize s) (~~~v) true).2).setPC
    (s.pc + if (outSize s).toNat < v.toNat then 80#64 else 16#64)

#print axioms fragments
#print axioms higher
#print axioms overflow

end Crypto.BlsExpandMessageXmd.ARM64
