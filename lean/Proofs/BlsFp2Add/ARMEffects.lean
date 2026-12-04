import Proofs.BlsFp2Add.ARMCode
import Proofs.BlsFp2Add.Limbs
import Proofs.BlsFpSub.ARMSerial

namespace Crypto.BlsFp2Add.ARM64

open Crypto.X25519.Add (Word)
open Crypto.X25519.Add.ARM64 (Frame)
open Crypto.BlsFpNeg (Words modulus modulusWords subLimbs)
open Crypto.BlsFpNeg.ARM64 (inputWords outputWords readWords writeWords nthWord)
open Crypto.BlsFpAdd (addResidues add_no_carry)
open Crypto.BlsFpAdd.ARM64 (additions add_effect reduce reduce_effect select select_effect)
open Crypto.BlsFpSub (addLimbs)
open Crypto.BlsFpSub.ARM64 (Reads Writes constants constants_effect)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8500000 in
theorem inputs_effect (high : Bool) (s : Arm64.State) (left : Reads s.mem (s.readReg64 .x1 + offset high))
    (right : Reads s.mem (s.readReg64 .x2 + offset high)) :
    let out := runDecoded (inputs high) s
    Frame s out ∧ inputWords out = readWords s.mem (s.readReg64 .x1 + offset high) ∧
      outputWords out = readWords s.mem (s.readReg64 .x2 + offset high) ∧ out.pc = s.pc + 24 := by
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
  cases high <;>
    simp (config := {decide := true}) [offset, Arm64.Reg.x1, Arm64.Reg.x2, BitVec.add_assoc] at a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 <;>
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [inputs, offset, runDecoded, inputWords, outputWords, readWords, Arm64.execInstWithSvc,
      Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode, Arm64.State.writeReg, Arm64.Memory.readSized, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2,
      Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9,
      Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.lr,
      BitVec.add_assoc, a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem stores_effect (high : Bool) (s : Arm64.State) (write : Writes s.mem (s.readReg64 .x0 + offset high)) :
    let out := runDecoded (stores high) s
    out.mem = writeWords s.mem (s.readReg64 .x0 + offset high) (inputWords s) ∧
      out.pc = s.pc + 12#64 ∧ out.sp = s.sp ∧ out.status = s.status := by
  have h0 := write 0
  have h1 := write 1
  have h2 := write 2
  have h3 := write 3
  have h4 := write 4
  have h5 := write 5
  cases high <;>
    simp (config := {decide := true}) [offset, Arm64.Reg.x0, BitVec.add_assoc] at h0 h1 h2 h3 h4 h5 <;>
    simp (config := {decide := true}) [stores, offset, writeWords, Crypto.HMACSHA256.ARM64.writeWords, nthWord,
    runDecoded, inputWords, Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.writeSized,
    Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
    Arm64.Reg.x8, BitVec.add_assoc, h0, h1, h2, h3, h4, h5]

private theorem locate_effect (high : Bool) (s : Arm64.State) :
    let out := runDecoded (locate high) s
    Frame s out ∧ out.readReg64 .x16 = s.pc + BitVec.ofInt 64 (arm64ReferenceDelta - (phaseStart high : Int) - 52) ∧
      inputWords out = inputWords s ∧ out.readReg64 .x15 = s.readReg64 .x15 := by
  cases high <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [locate, runDecoded, Arm64.execInstWithSvc, inputWords,
      Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
      Arm64.Reg.x8, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.lr]

def constantAddr (high : Bool) (s : Arm64.State) : Word :=
  s.pc + BitVec.ofInt 64 (arm64ReferenceDelta - (phaseStart high : Int))

structure Operands (high : Bool) (s : Arm64.State) : Prop where
  left : Reads s.mem (s.readReg64 .x1 + offset high)
  right : Reads s.mem (s.readReg64 .x2 + offset high)
  pool : Reads s.mem (constantAddr high s)
  poolValue : readWords s.mem (constantAddr high s) = modulusWords
  output : Writes s.mem (s.readReg64 .x0 + offset high)
  leftCanonical : (readWords s.mem (s.readReg64 .x1 + offset high)).value < modulus
  rightCanonical : (readWords s.mem (s.readReg64 .x2 + offset high)).value < modulus

private theorem selection_flag (borrow : Bool) : decide (borrow.toNat ≤ false.toNat) = !borrow := by
  cases borrow <;> decide

private theorem phase_sequence (high : Bool) (s : Arm64.State) : runDecoded (phase high) s =
    runDecoded (stores high) (runDecoded select (runDecoded reduce (runDecoded constants
      (runDecoded (locate high) (runDecoded additions (runDecoded (inputs high) s)))))) := by
  simp only [phase, List.append_assoc, run_append]

attribute [local irreducible] runDecoded

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
theorem phase_effect (high : Bool) (s : Arm64.State) (ops : Operands high s) :
    let a := readWords s.mem (s.readReg64 .x1 + offset high)
    let b := readWords s.mem (s.readReg64 .x2 + offset high)
    let out := runDecoded (phase high) s
    out.mem = writeWords s.mem (s.readReg64 .x0 + offset high) (addResidues a b) ∧
      out.sp = s.sp ∧ out.status = s.status := by
  let a := readWords s.mem (s.readReg64 .x1 + offset high)
  let b := readWords s.mem (s.readReg64 .x2 + offset high)
  let sum := (addLimbs a b).1
  let loaded := runDecoded (inputs high) s
  let added := runDecoded additions loaded
  let addressed := runDecoded (locate high) added
  let copied := runDecoded constants addressed
  let reduced := runDecoded reduce copied
  let selected := runDecoded select reduced
  obtain ⟨inputFrame, left, right, inputPC⟩ := inputs_effect high s ops.left ops.right
  obtain ⟨sumFrame, sumWords, carry, sumPC⟩ := add_effect loaded
  rw [left, right] at sumWords carry
  have noCarry := add_no_carry a b ops.leftCanonical ops.rightCanonical
  have carryZero : added.readReg64 .x15 = BitVec.ofNat 64 false.toNat := by
    change added.readReg64 .x15 = _
    rw [carry, noCarry]
  obtain ⟨locateFrame, address, locatedWords, locatedCarry⟩ := locate_effect high added
  have beforeCopy : Frame s addressed := (inputFrame.trans sumFrame).trans locateFrame
  have pool : addressed.readReg64 .x16 = constantAddr high s := by
    rw [address, sumPC, inputPC]
    simp only [constantAddr, BitVec.add_assoc]
    congr 1
    cases high <;> decide
  have readable : Reads addressed.mem (addressed.readReg64 .x16) := by
    rw [beforeCopy.mem, pool]
    exact ops.pool
  obtain ⟨copyFrame, modulusRead, copiedWords, copiedCarry⟩ := constants_effect addressed readable
  rw [beforeCopy.mem, pool, ops.poolValue] at modulusRead
  have copiedSum : inputWords copied = sum := copiedWords.trans (locatedWords.trans sumWords)
  have copiedHigh : copied.readReg64 .x15 = BitVec.ofNat 64 false.toNat :=
    copiedCarry.trans (locatedCarry.trans carryZero)
  obtain ⟨reductionFrame, sumKept, difference, flag⟩ := reduce_effect copied false copiedHigh
  rw [copiedSum, modulusRead] at difference flag
  have resultFlag : reduced.pstate.c = !(subLimbs sum modulusWords).2 := flag.trans (selection_flag _)
  obtain ⟨selectionFrame, outWords⟩ := select_effect reduced
  have resultWords : inputWords selected = addResidues a b := by
    rw [outWords, resultFlag, difference, sumKept, copiedSum]
    unfold addResidues
    change (if !(subLimbs sum modulusWords).2 then (subLimbs sum modulusWords).1 else sum) =
      (if (subLimbs sum modulusWords).2 then sum else (subLimbs sum modulusWords).1)
    cases (subLimbs sum modulusWords).2 <;> rfl
  have frame : Frame s selected := ((beforeCopy.trans copyFrame).trans reductionFrame).trans selectionFrame
  have writable : Writes selected.mem (selected.readReg64 .x0 + offset high) := by
    rw [frame.mem, frame.output]
    exact ops.output
  obtain ⟨memory, _, stack, live⟩ := stores_effect high selected writable
  dsimp only
  rw [phase_sequence]
  exact ⟨by rw [memory, frame.mem, frame.output, resultWords],
    stack.trans frame.stack, live.trans frame.status⟩

end Crypto.BlsFp2Add.ARM64
