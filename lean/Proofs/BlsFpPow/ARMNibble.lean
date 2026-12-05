import Proofs.BlsFpPow.ARMCode
import Proofs.BlsFpPow.DigitWord
import Proofs.KzgFrInverse.ARMControl

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Kzg.FrInverse.ARM64 (addressMode fetchWord fetch_effect)

abbrev Word := BitVec 64

def selectWord : Instr := .bitfield .W64 .UBFM .x9 .x21 4 63
def scaleIndex : Instr := .bitfield .W64 .UBFM .x11 .x21 62 61
def shiftWord : Instr := .dataProc2 .W64 .LSRV .x10 .x10 .x11
def maskDigit : Instr := .logicalImm .W64 .ANDS .x22 .x10 15

def inspect : List Instr := [selectWord, fetchWord, scaleIndex, shiftWord, maskDigit]

theorem inspect_sites :
    ((arm64Instructions.drop (152 / 4)).take 5).mapM decodeChunk = some inspect ∧
    ((arm64Instructions.drop (344 / 4)).take 5).mapM decodeChunk = some inspect := by
  decide +kernel

def exponentAddress (s : State) (i : Nat) : Word :=
  s.readReg64 .x20 + BitVec.ofNat 64 (8 * (i / 16))

private theorem choose_word : ∀ i : Fin 96, BitVec.ofNat 64 i.val >>> 4 =
    BitVec.ofNat 64 (i.val / 16) := by decide +kernel

private theorem scale_index : ∀ i : Fin 96, BitVec.ofNat 64 i.val <<< 2 =
    BitVec.ofNat 64 (4 * i.val) := by decide +kernel

structure Inspected (before after : State) (digit : Nat) : Prop where
  value : after.readReg64 .x22 = BitVec.ofNat 64 digit
  zero : after.pstate.z = (digit == 0)
  pc : after.pc = before.pc + 20#64
  stack : after.sp = before.sp
  memory : after.mem = before.mem
  state : after.status = before.status
  index : after.readReg64 .x21 = before.readReg64 .x21
  address : after.readReg64 .x20 = before.readReg64 .x20
  result : after.readReg64 .x19 = before.readReg64 .x19

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem inspect_effect (s : State) (e : Nat) (i : Fin 96)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (readable : s.mem.canRead (exponentAddress s i.val) 8 = true)
    (literal : s.mem.read64 (exponentAddress s i.val) = exponentWord e (i.val / 16)) :
    Inspected s (runDecoded inspect s) (digit e i.val) := by
  let a := (s.writeReg64 .x9 (BitVec.ofNat 64 (i.val / 16))).advancePC
  let b := (a.writeReg64 .x10 (exponentWord e (i.val / 16))).advancePC
  let c := (b.writeReg64 .x11 (BitVec.ofNat 64 (4 * i.val))).advancePC
  let bits := exponentWord e (i.val / 16) >>> (4 * i.val % 64)
  let d := (c.writeReg64 .x10 bits).advancePC
  have first : execute selectWord s = a := by
    change (s.writeReg64 .x9 (s.readReg64 .x21 >>> 4)).advancePC = _
    rw [counter, choose_word i]
  have address : (evalAddrMode a addressMode).1 = exponentAddress s i.val := by
    change a.readReg64 .x20 + (a.readReg64 .x9 <<< 3) = _
    have source : a.readReg64 .x20 = s.readReg64 .x20 := by
      simp (config := {decide := true}) [a, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x9, Reg.x20]
    have word : a.readReg64 .x9 = BitVec.ofNat 64 (i.val / 16) := by
      simp (config := {decide := true}) [a, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x9]
    rw [source, word, exponentAddress, BitVec.shiftLeft_eq_mul_twoPow]
    change s.readReg64 .x20 + BitVec.ofNat 64 (i.val / 16) * BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  have fetched : execute fetchWord a = b := by
    rw [fetch_effect a _ address readable, show a.mem = s.mem from rfl, literal]
  have scaled : execute scaleIndex b = c := by
    change (b.writeReg64 .x11 (b.readReg64 .x21 <<< 2)).advancePC = _
    have saved : b.readReg64 .x21 = s.readReg64 .x21 := by
      simp (config := {decide := true}) [a, b, Reg.x9, Reg.x10, Reg.x21]
    rw [saved, counter, scale_index i]
  have shifted : execute shiftWord c = d := by
    change (c.writeReg64 .x10 (c.readReg64 .x10 >>> ((c.readReg64 .x11).toNat % 64))).advancePC = _
    have bound : 4 * i.val < 2 ^ 64 := by have := i.isLt; omega
    simp (config := {decide := true}) [a, b, c, d, bits, Reg.x9, Reg.x10, Reg.x11,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have digitValue : bits &&& 15#64 = BitVec.ofNat 64 (digit e i.val) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((digit_bound e i.val).trans (by decide))]
    exact digit_from_word e i.val
  have digitZero : (BitVec.ofNat 64 (digit e i.val) == 0#64) = (digit e i.val == 0) := by
    have fit := (digit_bound e i.val).trans (by decide : 16 < 2 ^ 64)
    by_cases zero : digit e i.val = 0
    · simp [zero]
    · have unequal : BitVec.ofNat 64 (digit e i.val) ≠ 0#64 := by
        intro h
        apply zero
        have equality := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat] at equality
        change digit e i.val % (2 ^ 64) = 0 at equality
        rwa [Nat.mod_eq_of_lt fit] at equality
      simp [zero, unequal]
  change Inspected s (execute maskDigit (execute shiftWord (execute scaleIndex
    (execute fetchWord (execute selectWord s))))) _
  rw [first, fetched, scaled, shifted]
  have read : d.readReg64 .x10 = bits := by simp (config := {decide := true}) [c, d, Reg.x10]
  have mask : execute maskDigit d =
      ((d.writeReg64 .x22 (bits &&& 15#64)).setPState
        { n := (bits &&& 15#64).msb, z := (bits &&& 15#64) == 0#64, c := false, v := false }).advancePC := by
    simp [execute, maskDigit, execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg, read]
  rw [mask, digitValue]
  constructor
  · change (d.writeReg64 .x22 (BitVec.ofNat 64 (digit e i.val))).readReg64 .x22 = _
    simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x22]
  · exact digitZero
  · change d.pc + 4#64 = _
    change ((((s.pc + 4#64) + 4#64) + 4#64) + 4#64) + 4#64 = _
    bv_omega
  · rfl
  · rfl
  · rfl
  all_goals
    simp (config := {decide := true}) [a, b, c, d, State.advancePC, State.setPState, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x19, Reg.x20, Reg.x21, Reg.x22]

end Crypto.BlsFpPow.ARM64
