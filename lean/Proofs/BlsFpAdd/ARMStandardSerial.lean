import Proofs.BlsFpAdd.ARMStandardPrefix
import Proofs.BlsFpAdd.ARMArithmetic
import Proofs.BlsFpSub.ARMSerial

namespace Crypto.BlsFpAdd.ARM64.Standard

open Crypto.X25519.Add (Word)
open Crypto.X25519.Add.ARM64 (Frame)
open Crypto.BlsFpNeg (Words modulus modulusWords subLimbs)
open Crypto.BlsFpNeg.ARM64 (inputWords outputWords readWords writeWords nthWord)
open Crypto.BlsFpSub (addLimbs)
open Crypto.BlsFpSub.ARM64 (Reads Writes inputs constants inputs_effect constants_effect)
open Crypto.BlsFpAdd.ARM64 (additions reduce select add_effect reduce_effect select_effect)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)

def locate : List Arm64.Instr := [.adr false .x16 (BitVec.ofNat 64 ((Crypto.BlsFpAdd.StandardImage.arm64ModulusOffset - 16) - 52))]

def stores : List Arm64.Instr :=
  [.stp .W64 .x3 .x4 (.Offset .x0 0), .stp .W64 .x5 .x6 (.Offset .x0 16),
   .stp .W64 .x7 .x8 (.Offset .x0 32), .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

def code : List Arm64.Instr := inputs ++ additions ++ locate ++ constants ++ reduce ++ select ++ stores

theorem decoded_exact : (Crypto.BlsFpAdd.StandardImage.arm64Instructions.drop 4).mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by decide +kernel

def constantAddr (s : Arm64.State) : Word := s.pc + BitVec.ofNat 64 (Crypto.BlsFpAdd.StandardImage.arm64ModulusOffset - 16)

structure Operands (s : Arm64.State) : Prop where
  left : Reads s.mem (s.readReg64 .x1)
  right : Reads s.mem (s.readReg64 .x2)
  pool : Reads s.mem (constantAddr s)
  poolValue : readWords s.mem (constantAddr s) = modulusWords
  output : Writes s.mem (s.readReg64 .x0)
  leftCanonical : (readWords s.mem (s.readReg64 .x1)).value < modulus
  rightCanonical : (readWords s.mem (s.readReg64 .x2)).value < modulus

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem stores_effect (s : Arm64.State) (write : Writes s.mem (s.readReg64 .x0)) :
    let out := runDecoded stores s
    out.mem = writeWords s.mem (s.readReg64 .x0) (inputWords s) ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x0 = 0#64 := by
  have h0 := write 0
  have h1 := write 1
  have h2 := write 2
  have h3 := write 3
  have h4 := write 4
  have h5 := write 5
  simp (config := {decide := true}) [Arm64.Reg.x0] at h0 h1 h2 h3 h4 h5
  simp (config := {decide := true}) [stores, writeWords, Crypto.HMACSHA256.ARM64.writeWords, nthWord,
    runDecoded, inputWords, Arm64.execInstWithSvc, Arm64.execStp, Arm64.execMoveWide, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.writeSized,
    Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
    Arm64.Reg.x8, Arm64.Reg.lr, BitVec.add_assoc, h0, h1, h2, h3, h4, h5]
  all_goals simp [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.RegFile.read, Arm64.RegFile.write]


private theorem locate_effect (s : Arm64.State) :
    let out := runDecoded locate s
    Frame s out ∧ out.readReg64 .x16 = s.pc + BitVec.ofNat 64 ((Crypto.BlsFpAdd.StandardImage.arm64ModulusOffset - 16) - 52) ∧
      inputWords out = inputWords s ∧ out.readReg64 .x15 = s.readReg64 .x15 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [locate, runDecoded, Arm64.execInstWithSvc, inputWords,
      Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
      Arm64.Reg.x8, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.lr]

private theorem selection_flag (borrow : Bool) : decide (borrow.toNat ≤ false.toNat) = !borrow := by
  cases borrow <;> decide

def execute (s : Arm64.State) : Arm64.State := runDecoded code s

private theorem sequence (s : Arm64.State) : execute s =
    runDecoded stores (runDecoded select (runDecoded reduce (runDecoded constants
      (runDecoded locate (runDecoded additions (runDecoded inputs s)))))) := by
  simp only [execute, code, List.append_assoc, run_append]

attribute [local irreducible] runDecoded

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
theorem serial (s : Arm64.State) (ops : Operands s) :
    let a := readWords s.mem (s.readReg64 .x1)
    let b := readWords s.mem (s.readReg64 .x2)
    let out := execute s
    out.mem = writeWords s.mem (s.readReg64 .x0) (addResidues a b) ∧ out.pc = s.readReg64 .lr ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x0 = 0#64 := by
  let a := readWords s.mem (s.readReg64 .x1)
  let b := readWords s.mem (s.readReg64 .x2)
  let sum := (addLimbs a b).1
  let loaded := runDecoded inputs s
  let added := runDecoded additions loaded
  let addressed := runDecoded locate added
  let copied := runDecoded constants addressed
  let reduced := runDecoded reduce copied
  let selected := runDecoded select reduced
  obtain ⟨inputFrame, left, right, inputPC⟩ := inputs_effect s ops.left ops.right
  obtain ⟨sumFrame, sumWords, carry, sumPC⟩ := add_effect loaded
  rw [left, right] at sumWords carry
  have noCarry := add_no_carry a b ops.leftCanonical ops.rightCanonical
  have carryZero : added.readReg64 .x15 = BitVec.ofNat 64 false.toNat := by
    change added.readReg64 .x15 = _
    rw [carry, noCarry]
  obtain ⟨locateFrame, address, locatedWords, locatedCarry⟩ := locate_effect added
  have beforeCopy : Frame s addressed := (inputFrame.trans sumFrame).trans locateFrame
  have pool : addressed.readReg64 .x16 = constantAddr s := by
    rw [address, sumPC, inputPC]
    simp only [constantAddr, BitVec.add_assoc]
    rfl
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
  have writable : Writes selected.mem (selected.readReg64 .x0) := by
    rw [frame.mem, frame.output]
    exact ops.output
  obtain ⟨memory, ret, stack, live, status⟩ := stores_effect selected writable
  dsimp only
  rw [sequence]
  exact ⟨by rw [memory, frame.mem, frame.output, resultWords],
    ret.trans frame.link, stack.trans frame.stack, live.trans frame.status, status⟩


def fullCode : List Arm64.Instr := entryMoves ++ code

theorem full_decoded_exact : Crypto.BlsFpAdd.StandardImage.arm64Instructions.mapM
    Crypto.Keccak256.ARM64.decodeChunk = some fullCode := by decide +kernel

set_option maxRecDepth 10000 in
theorem entry_serial (s : Arm64.State) (ops : Operands (runDecoded entryMoves s)) :
    let out := runDecoded fullCode s
    out.mem = writeWords s.mem (s.readReg64 .x2)
      (addResidues (readWords s.mem (s.readReg64 .x0)) (readWords s.mem (s.readReg64 .x1))) ∧
    out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x0 = 0#64 := by
  have effects := prefix_effect s
  have core := serial (runDecoded entryMoves s) ops
  simp only [fullCode, run_append]
  obtain ⟨out0, out1, out2, link, mem, stack, live, _⟩ := effects
  simpa only [out0, out1, out2, link, mem, stack, live] using core

#print axioms entry_serial

end Crypto.BlsFpAdd.ARM64.Standard
