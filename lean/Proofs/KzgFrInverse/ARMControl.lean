import Proofs.KzgFrInverse.ARMCode
import Proofs.KzgFrPow.ExponentWords
import Proofs.ARM64.LinkedExecution

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Kzg.FrPow (ExponentWords inverseWords)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

abbrev Word := BitVec 64

def addressMode : AddrMode := .RegOffset .x20 .x9 .UXTX 3

def selectWord : Instr := .bitfield .W64 .UBFM .x9 .x21 6 63
def fetchWord : Instr := .ldr .W64 .X64 false .x10 addressMode
def shiftWord : Instr := .dataProc2 .W64 .LSRV .x10 .x10 .x21

def exponentAddress (s : State) (index : Nat) : Word :=
  s.readReg64 .x20 + BitVec.ofNat 64 (8 * (index / 64))

theorem select_effect (s : State) :
    execute selectWord s = (s.writeReg64 .x9 (s.readReg64 .x21 >>> 6)).advancePC := rfl

theorem fetch_effect (s : State) (address : Word) (ea : (evalAddrMode s addressMode).1 = address)
    (allowed : s.mem.canRead address 8 = true) :
    execute fetchWord s = (s.writeReg64 .x10 (s.mem.read64 address)).advancePC := by
  have operands : evalAddrMode s addressMode = (address, none) := Prod.ext ea rfl
  simp [execute, fetchWord, execInstWithSvc, execLdr, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, operands, allowed, Memory.readSized, MemWidth.bytes, State.writeReg] <;> simp [addressMode, Reg.x20]

theorem shift_effect (s : State) :
    execute shiftWord s = (s.writeReg64 .x10 (s.readReg64 .x10 >>> ((s.readReg64 .x21).toNat % 64))).advancePC := rfl

def checkedBitFor (e : ExponentWords) (s : State) (index : Nat) : State :=
  ((s.writeReg64 .x9 (BitVec.ofNat 64 (index / 64))).writeReg64 .x10
    (e.word (index / 64) >>> (index % 64))).setPC (s.pc + 12#64)

theorem bit_effect_for (e : ExponentWords) (s : State) (index : Nat) (range : index < 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 index)
    (readable : s.mem.canRead (exponentAddress s index) 8 = true)
    (literal : s.mem.read64 (exponentAddress s index) = e.word (index / 64)) :
    runDecoded examineBit s = checkedBitFor e s index := by
  have extracted : BitVec.ofNat 64 index >>> 6 = BitVec.ofNat 64 (index / 64) := by
    apply BitVec.eq_of_toNat_eq
    have hi : index < 2 ^ 64 := by omega
    have hq : index / 64 < 2 ^ 64 := by omega
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hq]
  let a := (s.writeReg64 .x9 (BitVec.ofNat 64 (index / 64))).advancePC
  let b := (a.writeReg64 .x10 (e.word (index / 64))).advancePC
  have addr : (evalAddrMode a addressMode).1 = exponentAddress s index := by
    change a.readReg64 .x20 + (a.readReg64 .x9 <<< 3) = _
    have base : a.readReg64 .x20 = s.readReg64 .x20 := by
      simp [a, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x9, Reg.x20]
    have limb : a.readReg64 .x9 = BitVec.ofNat 64 (index / 64) := by
      simp [a, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x9]
    rw [base, limb, exponentAddress, BitVec.shiftLeft_eq_mul_twoPow]
    change s.readReg64 .x20 + BitVec.ofNat 64 (index / 64) * BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  have fetched : execute fetchWord a = b := by rw [fetch_effect a _ addr readable]; rw [show a.mem = s.mem from rfl, literal]
  have shifted : (b.readReg64 .x21).toNat = index := by
    have same : b.readReg64 .x21 = s.readReg64 .x21 := by
      simp [a, b, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x21]
    rw [same, counter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have value : b.readReg64 .x10 = e.word (index / 64) := by
    simp [b, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x10]
  change execute shiftWord (execute fetchWord (execute selectWord s)) = _
  rw [select_effect, counter, extracted]
  change execute shiftWord (execute fetchWord a) = _
  rw [fetched, shift_effect, shifted, value]
  simp [a, b, checkedBitFor, State.advancePC, State.setPC, State.writeReg64, RegFile.write, Reg.x9, Reg.x10,
    BitVec.add_assoc]
  funext i
  by_cases same : i = 10#5 <;> simp [same]

theorem inspect_result_for (e : ExponentWords) (s : State) (index : Nat) (range : index < 256) :
    ((checkedBitFor e s index).readReg64 .x10).getLsbD 0 = e.value.testBit index := by
  have word : (checkedBitFor e s index).readReg64 .x10 = e.word (index / 64) >>> (index % 64) := by
    simp [checkedBitFor, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x10]
  rw [word, BitVec.getLsbD_ushiftRight, Nat.add_zero]
  exact e.bit_correct index range

theorem scan_effect_for (e : ExponentWords) (s : State) (index : Nat) (range : index < 256) :
    (execute scanBranch (checkedBitFor e s index)).pc =
      if e.value.testBit index then s.pc + 28#64 else s.pc + 16#64 := by
  have bit := inspect_result_for e s index range
  have branch (t : State) : execute scanBranch t =
      if (t.readReg64 .x10).getLsbD 0 then t.setPC (t.pc + 16#64) else t.advancePC := by
    change (if (t.readReg64 .x10).getLsbD 0 == true then t.setPC (t.pc + 16#64) else t.advancePC) = _
    cases (t.readReg64 .x10).getLsbD 0 <;> rfl
  rw [branch, bit]
  split <;> simp [checkedBitFor, State.setPC, State.advancePC, State.writeReg64, BitVec.add_assoc]

theorem round_test_effect_for (e : ExponentWords) (s : State) (index : Nat) (range : index < 256) :
    (execute roundBranch (checkedBitFor e s index)).pc =
      if e.value.testBit index then s.pc + 16#64 else s.pc + 32#64 := by
  have bit := inspect_result_for e s index range
  have branch (t : State) : execute roundBranch t =
      if (t.readReg64 .x10).getLsbD 0 then t.advancePC else t.setPC (t.pc + 20#64) := by
    change (if (t.readReg64 .x10).getLsbD 0 == false then t.setPC (t.pc + 20#64) else t.advancePC) = _
    cases (t.readReg64 .x10).getLsbD 0 <;> rfl
  rw [branch, bit]
  split <;> simp [checkedBitFor, State.setPC, State.advancePC, State.writeReg64, BitVec.add_assoc]

abbrev checkedBit := checkedBitFor inverseWords

theorem bit_effect (s : State) (index : Nat) (range : index < 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 index)
    (readable : s.mem.canRead (exponentAddress s index) 8 = true)
    (literal : s.mem.read64 (exponentAddress s index) = exponentWord (index / 64)) :
    runDecoded examineBit s = checkedBit s index :=
  bit_effect_for inverseWords s index range counter readable literal

theorem inspect_result (s : State) (index : Nat) (range : index < 256) :
    ((checkedBit s index).readReg64 .x10).getLsbD 0 = inverseExponent.testBit index :=
  inspect_result_for inverseWords s index range

theorem scan_effect (s : State) (index : Nat) (range : index < 256) :
    (execute scanBranch (checkedBit s index)).pc =
      if inverseExponent.testBit index then s.pc + 28#64 else s.pc + 16#64 :=
  scan_effect_for inverseWords s index range

theorem round_test_effect (s : State) (index : Nat) (range : index < 256) :
    (execute roundBranch (checkedBit s index)).pc =
      if inverseExponent.testBit index then s.pc + 16#64 else s.pc + 32#64 :=
  round_test_effect_for inverseWords s index range

end Crypto.Kzg.FrInverse.ARM64
