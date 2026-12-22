import Proofs.Secp256k1Sign.Operand
import Models.Secp256k1SignImage
import Proofs.Secp256k1ECDH.ARMGatePrepare

namespace Crypto.Secp256k1.Sign.ARM64
open ECDH.ARM64 (run_append)
open SignImage.ARM64
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Secp256k1.PublicKey (order valid orderWords orderWords_value limbOr limbOr_zero accept_limbs)

open Arm64
open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64 trace_read_reg_set_pc)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (limbs modulusLimbs compareModulus compare_effect)
open Crypto.BlsSecretKey.ARM64 (Reads)

set_option maxRecDepth 15000
set_option maxHeartbeats 4600000

def span (os : SignImage.ARM64.System) (start count : Nat) : List Instr :=
  ((((instructions os).drop start).take count).mapM decodeChunk).getD []

def loadOrder : List Instr :=
  [.ldp .W64 false .x13 .x14 (.Offset .x26 0),
   .ldp .W64 false .x15 .x16 (.Offset .x26 16)]

def combine : List Instr :=
  [.logicalShift .W64 .ORR .x13 .x9 .x10 .LSL 0,
   .logicalShift .W64 .ORR .x14 .x11 .x12 .LSL 0,
   .logicalShift .W64 .ORR .x13 .x13 .x14 .LSL 0]

def check := (loadOrder ++ compareModulus) ++ combine

def selectGate : Instr := .condSelect .W64 .CSEL .x13 .x13 .xzr .CC
def rejectStatus : Instr := .moveWide .W64 .MOVZ .x0 4 0
def rejectGate : Instr := .cbz .W64 false .x13 0x530#64

def gate := check ++ [selectGate, rejectStatus, rejectGate]

theorem gate_bytes (os) : span os 19 12 = gate := by cases os <;> decide +kernel
theorem nonce_check_bytes (os) : span os 201 9 = check := by cases os <;> decide +kernel

private def statusSet (s : State) := (s.writeReg64 .x0 4#64).setPC (s.pc + 4#64)

private theorem set_status (s : State) : runDecoded [rejectStatus] s = statusSet s := by
  simp [rejectStatus, statusSet, runDecoded, execInstWithSvc, execMoveWide, State.advancePC, State.setPC,
    State.writeReg64, State.writeReg]

private def combined (s : State) : State :=
  let lo := s.writeReg64 .x13 ((limbs s).low ||| (limbs s).midLow)
  let hi := lo.writeReg64 .x14 ((limbs s).midHigh ||| (limbs s).high)
  (hi.writeReg64 .x13 (limbOr (limbs s))).setPC (s.pc + 12#64)

private theorem combine_effect (s : State) : runDecoded combine s = combined s := by
  simp (config := {decide := true}) [combine, combined, limbs, limbOr, runDecoded, execInstWithSvc,
    execLogicalShift, evalLogical, shiftVal, shift64, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc, BitVec.or_assoc]

def loadAt (s : State) := s.readReg64 .x26

private def orderLoaded (s : State) : State :=
  let addr := loadAt s
  let words := readLimbs s.mem addr
  let first := s.writeReg64 .x13 words.low
  let second := (first.writeReg64 .x14 words.midLow).writeReg64 .x15 words.midHigh
  (second.writeReg64 .x16 words.high).setPC (s.pc + 8#64)

private theorem load_effect (s : State) (readable : Reads s.mem (loadAt s)) :
    runDecoded loadOrder s = orderLoaded s := by
  have h0 := readable 0
  have h1 := readable 1
  have h2 := readable 2
  have h3 := readable 3
  simp (config := {decide := true}) [loadAt, loadOrder, orderLoaded, readLimbs, runDecoded, execInstWithSvc,
    execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized,
    State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.setPC, State.advancePC,
    RegFile.read, RegFile.write, BitVec.add_assoc] at *
  all_goals simp_all [BitVec.add_assoc]

theorem gate_selected (s : State) :
    runDecoded [selectGate] s =
      (s.writeReg64 .x13 (if s.pstate.c then 0 else s.readReg64 .x13)).setPC (s.pc + 4#64) := by
  cases carry : s.pstate.c <;> simp (config := {decide := true})
    [selectGate, runDecoded, execInstWithSvc, execCondSelect, ConditionHolds,
      State.advancePC, State.setPC, State.readReg64, State.readReg, State.writeReg64, State.writeReg, carry]

theorem gate_branched (s : State) :
    runDecoded [rejectGate] s =
      s.setPC (s.pc + if s.readReg64 .x13 = 0#64 then 0x530#64 else 4#64) := by
  by_cases h : s.readReg64 .x13 = 0#64
  · have read : s.readReg .W64 .x13 = 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [rejectGate, runDecoded, execInstWithSvc, read, h, State.advancePC, State.setPC]
  · have read : s.readReg .W64 .x13 ≠ 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [rejectGate, runDecoded, execInstWithSvc, read, h, State.advancePC, State.setPC]

structure Checked (s t : State) : Prop where
  combined : t.readReg64 .x13 = limbOr (limbs s)
  carry : t.pstate.c = !(Crypto.P256.ModAdd.subLimbs (limbs s) orderWords).2
  pc : t.pc = s.pc + 36#64
  scalar : limbs t = limbs s
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  saved : ∀ i : BitVec 5, 18#5 ≤ i → i < 31#5 → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

set_option linter.unusedSimpArgs false in
theorem check_effect (s : State) (readable : Reads s.mem (loadAt s))
    (table : readLimbs s.mem (loadAt s) = orderWords) :
    Checked s (runDecoded check s) := by
  rw [check, run_append, run_append, load_effect _ readable, combine_effect]
  let a := orderLoaded s
  let b := runDecoded compareModulus a
  have cmp : Crypto.P256.PointLoad.ARM64.Comparison a b := compare_effect a
  have key : limbs a = limbs s := by
    simp (config := {decide := true}) [limbs, a, orderLoaded, State.writeReg64, State.readReg64,
      State.setPC, RegFile.read, RegFile.write]
  have modulus : modulusLimbs a = orderWords := by
    rw [← table]
    simp (config := {decide := true}) [modulusLimbs, a, orderLoaded, State.writeReg64, State.readReg64,
      State.setPC, RegFile.read, RegFile.write]
  change Checked s (combined b)
  constructor
  · simp (config := {decide := true}) [combined, State.writeReg64, State.readReg64, State.setPC,
      RegFile.read, RegFile.write]
    rw [← key]
    simp only [limbs, State.readReg64, cmp.registers]
  · change b.pstate.c = _
    rw [cmp.carry, key, modulus]
  · change b.pc + 12#64 = _
    rw [cmp.pc]
    change s.pc + 8#64 + 16#64 + 12#64 = _
    simp [BitVec.add_assoc]
  · rw [← key]
    simp (config := {decide := true}) [combined, limbs, State.writeReg64, State.readReg64, State.setPC,
      RegFile.read, RegFile.write, cmp.registers]
  · exact cmp.memory
  · exact cmp.stack
  · exact cmp.status
  · intro i low high
    have h13 : 13#5 ≠ i := by intro eq; subst i; contradiction
    have h14 : 14#5 ≠ i := by intro eq; subst i; contradiction
    have h15 : 15#5 ≠ i := by intro eq; subst i; contradiction
    have h16 : 16#5 ≠ i := by intro eq; subst i; contradiction
    simp [combined, State.writeReg64, State.readReg64, State.setPC,
      RegFile.read, RegFile.write, cmp.registers, a, orderLoaded, Reg.x13, Reg.x14, Reg.x15, Reg.x16,
      h13, h14, h15, h16, Ne.symm h13, Ne.symm h14, Ne.symm h15, Ne.symm h16]

theorem Checked.zero {s t : State} (h : Checked s t) :
    (if t.pstate.c then 0#64 else t.readReg64 .x13) = 0#64 ↔ valid (limbs s).value = false := by
  rw [h.carry, h.combined, ← accept_limbs]
  cases (Crypto.P256.ModAdd.subLimbs (limbs s) orderWords).2 <;> simp

structure Tested (s t : State) : Prop where
  pc : t.pc = s.pc + (if valid (limbs s).value then 48#64 else 0x55c#64)
  status : t.readReg64 .x0 = 4#64
  scalar : limbs t = limbs s
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  saved : ∀ i : BitVec 5, 18#5 ≤ i → i < 31#5 → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

attribute [local irreducible] runDecoded

theorem test_scalar (s : State) (readable : Reads s.mem (loadAt s))
    (table : readLimbs s.mem (loadAt s) = orderWords) :
    Tested s (runDecoded gate s) := by
  let a := runDecoded check s
  have first : Checked s a := check_effect s readable table
  let t := statusSet ((a.writeReg64 .x13 (if a.pstate.c then 0 else a.readReg64 .x13)).setPC (a.pc + 4#64))
  have finish : runDecoded gate s = runDecoded [rejectGate] t := by
    change runDecoded (check ++ ([selectGate] ++ ([rejectStatus] ++ [rejectGate]))) s = _
    rw [run_append, run_append, run_append, gate_selected, set_status]
  have test : t.readReg64 .x13 = 0#64 ↔ valid (limbs s).value = false := by
    rw [← first.zero]
    simp (config := {decide := true}) [t, statusSet, State.readReg64, State.writeReg64,
      State.setPC, RegFile.read, RegFile.write]
  rw [finish, gate_branched]
  constructor
  · change t.pc + (if t.readReg64 .x13 = 0#64 then 0x530#64 else 4#64) = _
    have hpc : t.pc = s.pc + 44#64 := by
      change a.pc + 4#64 + 4#64 = _
      rw [first.pc]
      simp [BitVec.add_assoc]
    simp only [hpc, test]
    cases valid (limbs s).value <;> simp [BitVec.add_assoc]
  · simp (config := {decide := true}) [t, statusSet, State.readReg64, State.writeReg64,
      State.setPC, RegFile.read, RegFile.write]
  · rw [← first.scalar]
    simp (config := {decide := true}) [limbs, t, statusSet, State.readReg64, State.writeReg64,
      State.setPC, RegFile.read, RegFile.write]
  · exact first.memory
  · exact first.stack
  · exact first.live
  · intro i low high
    have h13 : i ≠ 13#5 := by intro eq; subst i; contradiction
    have h0 : i ≠ 0#5 := by intro eq; subst i; contradiction
    rw [← first.saved i low high]
    simp [t, statusSet, State.readReg64, State.writeReg64, State.setPC,
      RegFile.read, RegFile.write, Reg.x13, Reg.x0, h0, h13, Ne.symm h13, Ne.symm h0]

end Crypto.Secp256k1.Sign.ARM64
