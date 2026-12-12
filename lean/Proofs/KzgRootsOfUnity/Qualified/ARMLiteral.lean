import Proofs.KzgRootsOfUnity.Qualified.ARMShifts
import Proofs.KzgFrFromU64.ARMEntry
import Proofs.KzgFrPow.WordLayout

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)

abbrev afterExponentLoad (s : State) : State := runDecoded exponentLoad s

theorem exponent_load (s : State) (address : Word)
    (addressing : s.pc + BitVec.ofNat 64 (arm64ExponentOffset - 0x38) = address)
    (first : s.mem.canRead address 8 = true)
    (second : s.mem.canRead (address + 8#64) 8 = true)
    (third : s.mem.canRead (address + 16#64) 8 = true)
    (fourth : s.mem.canRead (address + 24#64) 8 = true) :
    (afterExponentLoad s).readReg64 .x12 = s.mem.readSized .X64 false address ∧
    (afterExponentLoad s).readReg64 .x13 = s.mem.readSized .X64 false (address + 8#64) ∧
    (afterExponentLoad s).readReg64 .x14 = s.mem.readSized .X64 false (address + 16#64) ∧
    (afterExponentLoad s).readReg64 .x15 = s.mem.readSized .X64 false (address + 24#64) ∧
    (afterExponentLoad s).readReg64 .x9 = s.readReg64 .x9 ∧
    (afterExponentLoad s).readReg64 .x10 = s.readReg64 .x10 ∧
    (afterExponentLoad s).pc = s.pc + 12#64 ∧ (afterExponentLoad s).sp = s.sp ∧
    (afterExponentLoad s).mem = s.mem ∧ (afterExponentLoad s).status = s.status := by
  simp (config := {decide := true}) [afterExponentLoad, exponentLoad, runDecoded,
    execInstWithSvc, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, addressing, first, second,
    third, fourth, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
    State.advancePC, RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12,
    Reg.x13, Reg.x14, Reg.x15, BitVec.add_assoc]

def shiftedWords (s : State) : Crypto.P256.ModAdd.Words :=
  ⟨s.readReg64 .x12, s.readReg64 .x13, s.readReg64 .x14, s.readReg64 .x15⟩

open Crypto.P256.ModAdd.ARM64 (wordAt writeLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Kzg.FrFromU64.ARM64 (store_pair)

theorem exponent_write (s : State) (aligned : s.spAligned = true)
    (write : ∀ i : Fin 4, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded writeExponent s =
      (s.setMem (writeLimbs s.mem s.sp (shiftedWords s))).setPC (s.pc + 8#64) := by
  have w0 : s.mem.canWrite (s.sp + 0#64) 8 = true := by simpa using write 0
  have w1 : s.mem.canWrite (s.sp + 0#64 + 8#64) 8 = true := by simpa using write 1
  let first := (s.setMem ((s.mem.write64 (s.sp + 0#64) (s.readReg64 .x12)).write64
    (s.sp + 0#64 + 8#64) (s.readReg64 .x13))).setPC (s.pc + 4#64)
  have w2 : first.mem.canWrite (first.sp + 16#64) 8 = true := by
    change (((s.mem.write64 _ _).write64 _ _).canWrite (s.sp + 16#64) 8 = true)
    simpa using write 2
  have w3 : first.mem.canWrite (first.sp + 16#64 + 8#64) 8 = true := by
    change (((s.mem.write64 _ _).write64 _ _).canWrite (s.sp + 16#64 + 8#64) 8 = true)
    simpa [BitVec.add_assoc] using write 3
  change runDecoded [.stp .W64 .x14 .x15 (.Offset .sp 16)]
    (runDecoded [.stp .W64 .x12 .x13 (.Offset .sp 0)] s) = _
  have firstEffect : runDecoded [.stp .W64 .x12 .x13 (.Offset .sp 0)] s = first :=
    store_pair s .x12 .x13 0 aligned w0 w1
  have firstAligned : first.spAligned = true := aligned
  rw [firstEffect, store_pair first .x14 .x15 16 firstAligned w2 w3]
  simp [first, shiftedWords, writeLimbs, wordAt, writeWords, State.setMem, State.setPC,
    State.readReg64, State.readReg, BitVec.add_assoc]

open Crypto.Kzg.FrPow (limb limbAt ExponentWords)

theorem exponent_limbs (s : State) (k : Nat) (positive : 1 ≤ k) (small : k ≤ 32)
    (count : s.readReg64 .x9 = BitVec.ofNat 64 k)
    (negativeCount : s.readReg64 .x10 = -(BitVec.ofNat 64 k))
    (w0 : s.readReg64 .x12 = limb modulusMinusOne 0)
    (w1 : s.readReg64 .x13 = limb modulusMinusOne 1)
    (w2 : s.readReg64 .x14 = limb modulusMinusOne 2)
    (w3 : s.readReg64 .x15 = limb modulusMinusOne 3) (i : Nat) (fit : i < 4) :
    limbAt (shiftedWords (afterExponentShift s)) i = (ExponentWords.ofNat (exponent (2 ^ k))).word i := by
  obtain ⟨first, second, third, last, _⟩ := exponent_shift_words s k positive small count negativeCount
  change limbAt (shiftedWords (afterExponentShift s)) i = limb (exponent (2 ^ k)) i
  rw [exponent_word i k positive small]
  interval_cases i
  · change (afterExponentShift s).readReg64 .x12 = _
    rw [first, w0, w1]
  · change (afterExponentShift s).readReg64 .x13 = _
    rw [second, w1, w2]
  · change (afterExponentShift s).readReg64 .x14 = _
    rw [third, w2, w3]
  · change (afterExponentShift s).readReg64 .x15 = _
    rw [last, w3, show 3 + 1 = (4 : Nat) from rfl, modulus_top_zero]
    simp [shiftWindow]

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
