import Proofs.BlsFpSub.ARMStandardPrefix
import Proofs.BlsFpSub.ARMEffects

namespace Crypto.BlsFpSub.ARM64.Standard

open Crypto.BlsFpSub.ARM64 (Reads Writes inputs differences constants mask correction inputs_effect differences_effect constants_effect mask_effect correction_effect)
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words subLimbs modulusWords)
open Crypto.BlsFpNeg.ARM64 (inputWords outputWords readWords writeWords nthWord)
open Crypto.X25519.Add.ARM64 (Frame)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305 (addWord addWord_value)
open Crypto.Poly1305.ARM64 (run_append)

def locate : List Arm64.Instr := [.adr false .x16 (BitVec.ofNat 64 ((Crypto.BlsFpSub.StandardImage.arm64ModulusOffset - 16) - 52))]
def stores : List Arm64.Instr :=
  [.stp .W64 .x3 .x4 (.Offset .x0 0), .stp .W64 .x5 .x6 (.Offset .x0 16),
   .stp .W64 .x7 .x8 (.Offset .x0 32), .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]
def code : List Arm64.Instr := inputs ++ differences ++ locate ++ constants ++ mask ++ correction ++ stores

theorem decoded_exact : (Crypto.BlsFpSub.StandardImage.arm64Instructions.drop 4).mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by decide +kernel

def constantAddr (s : Arm64.State) : Word := s.pc + BitVec.ofNat 64 (Crypto.BlsFpSub.StandardImage.arm64ModulusOffset - 16)

structure Operands (s : Arm64.State) : Prop where
  left : Reads s.mem (s.readReg64 .x1)
  right : Reads s.mem (s.readReg64 .x2)
  pool : Reads s.mem (constantAddr s)
  poolValue : readWords s.mem (constantAddr s) = modulusWords
  output : Writes s.mem (s.readReg64 .x0)

private theorem locate_effect (s : Arm64.State) :
    let out := runDecoded locate s
    Frame s out ∧ out.readReg64 .x16 = s.pc + BitVec.ofNat 64 ((Crypto.BlsFpSub.StandardImage.arm64ModulusOffset - 16) - 52) ∧
      inputWords out = inputWords s ∧ out.readReg64 .x15 = s.readReg64 .x15 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [locate, runDecoded, Arm64.execInstWithSvc, inputWords,
      Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
      Arm64.Reg.x8, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.lr]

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

def execute (s : Arm64.State) : Arm64.State := runDecoded code s

private theorem sequence (s : Arm64.State) : execute s =
    runDecoded stores (runDecoded correction (runDecoded mask (runDecoded constants
      (runDecoded locate (runDecoded differences (runDecoded inputs s)))))) := by
  simp only [execute, code, List.append_assoc, run_append]

attribute [local irreducible] runDecoded

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
theorem serial (s : Arm64.State) (ops : Operands s) :
    let a := readWords s.mem (s.readReg64 .x1)
    let b := readWords s.mem (s.readReg64 .x2)
    let out := execute s
    out.mem = writeWords s.mem (s.readReg64 .x0) (subtractResidues a b) ∧ out.pc = s.readReg64 .lr ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x0 = 0#64 := by
  let a := readWords s.mem (s.readReg64 .x1)
  let b := readWords s.mem (s.readReg64 .x2)
  let difference := subLimbs a b
  let loaded := runDecoded inputs s
  let subtracted := runDecoded differences loaded
  let addressed := runDecoded locate subtracted
  let copied := runDecoded constants addressed
  let masked := runDecoded mask copied
  let corrected := runDecoded correction masked
  obtain ⟨inputFrame, left, right, inputPC⟩ := inputs_effect s ops.left ops.right
  obtain ⟨subtractFrame, subtractedWords, flag, subtractPC⟩ := differences_effect loaded
  rw [left, right] at subtractedWords flag
  obtain ⟨locateFrame, address, locatedWords, locatedFlag⟩ := locate_effect subtracted
  have beforeCopy : Frame s addressed := (inputFrame.trans subtractFrame).trans locateFrame
  have pool : addressed.readReg64 .x16 = constantAddr s := by
    rw [address, subtractPC, inputPC]
    simp only [constantAddr, BitVec.add_assoc]
    rfl
  have readable : Reads addressed.mem (addressed.readReg64 .x16) := by
    rw [beforeCopy.mem, pool]
    exact ops.pool
  obtain ⟨copyFrame, modulusRead, copiedWords, copiedFlag⟩ := constants_effect addressed readable
  rw [beforeCopy.mem, pool, ops.poolValue] at modulusRead
  obtain ⟨maskFrame, keptDifference, maskValue⟩ := mask_effect copied
  obtain ⟨correctionFrame, result⟩ := correction_effect masked
  rw [keptDifference, copiedWords, locatedWords, subtractedWords,
      maskValue, modulusRead, copiedFlag, locatedFlag, flag, correction_value] at result
  have resultWords : inputWords corrected = subtractResidues a b := result
  have frame : Frame s corrected := ((beforeCopy.trans copyFrame).trans maskFrame).trans correctionFrame
  have writable : Writes corrected.mem (corrected.readReg64 .x0) := by
    rw [frame.mem, frame.output]
    exact ops.output
  obtain ⟨memory, ret, stack, live, status⟩ := stores_effect corrected writable
  dsimp only
  rw [sequence]
  exact ⟨by rw [memory, frame.mem, frame.output, resultWords],
    ret.trans frame.link, stack.trans frame.stack, live.trans frame.status, status⟩

def fullCode : List Arm64.Instr := entryMoves ++ code

theorem full_decoded_exact : Crypto.BlsFpSub.StandardImage.arm64Instructions.mapM
    Crypto.Keccak256.ARM64.decodeChunk = some fullCode := by decide +kernel

set_option maxRecDepth 10000 in
theorem entry_serial (s : Arm64.State) (ops : Operands (runDecoded entryMoves s)) :
    let out := runDecoded fullCode s
    out.mem = writeWords s.mem (s.readReg64 .x2)
      (subtractResidues (readWords s.mem (s.readReg64 .x0)) (readWords s.mem (s.readReg64 .x1))) ∧
    out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x0 = 0#64 := by
  have effects := prefix_effect s
  have core := serial (runDecoded entryMoves s) ops
  simp only [fullCode, run_append]
  obtain ⟨out0, out1, out2, link, mem, stack, live, _⟩ := effects
  simpa only [out0, out1, out2, link, mem, stack, live] using core

#print axioms entry_serial

end Crypto.BlsFpSub.ARM64.Standard
