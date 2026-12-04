import Proofs.BlsFp6Sub.ARMCode
import Proofs.BlsFp6Sub.Limbs
import Proofs.BlsFpSub.ARMSerial

namespace Crypto.BlsFp6Sub.ARM64

open Crypto.X25519.Add (Word)
open Crypto.X25519.Add.ARM64 (Frame)
open Crypto.BlsFpNeg (Words modulus modulusWords subLimbs)
open Crypto.BlsFpNeg.ARM64 (inputWords outputWords readWords writeWords nthWord)
open Crypto.BlsFpSub (subtractResidues correction_value)
open Crypto.BlsFpSub.ARM64 (Reads Writes differences differences_effect constants constants_effect
  mask mask_effect correction correction_effect)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8500000 in
theorem inputs_effect (lane : Fin 6) (s : Arm64.State) (left : Reads s.mem (s.readReg64 .x1 + offset lane))
    (right : Reads s.mem (s.readReg64 .x2 + offset lane)) :
    let out := runDecoded (inputs lane) s
    Frame s out ∧ inputWords out = readWords s.mem (s.readReg64 .x1 + offset lane) ∧
      outputWords out = readWords s.mem (s.readReg64 .x2 + offset lane) ∧ out.pc = s.pc + 24 := by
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
theorem stores_effect (lane : Fin 6) (s : Arm64.State) (write : Writes s.mem (s.readReg64 .x0 + offset lane)) :
    let out := runDecoded (stores lane) s
    out.mem = writeWords s.mem (s.readReg64 .x0 + offset lane) (inputWords s) ∧
      out.pc = s.pc + 12#64 ∧ out.sp = s.sp ∧ out.status = s.status := by
  have h0 := write 0
  have h1 := write 1
  have h2 := write 2
  have h3 := write 3
  have h4 := write 4
  have h5 := write 5
  simp (config := {decide := true}) [offset, Arm64.Reg.x0, BitVec.add_assoc] at h0 h1 h2 h3 h4 h5 <;>
    simp (config := {decide := true}) [stores, offset, writeWords, Crypto.HMACSHA256.ARM64.writeWords, nthWord,
    runDecoded, inputWords, Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.writeSized,
    Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
    Arm64.Reg.x8, BitVec.add_assoc, h0, h1, h2, h3, h4, h5]

def constantAddr (lane : Fin 6) (s : Arm64.State) : Word :=
  s.pc + BitVec.ofInt 64 (arm64ReferenceDelta - (phaseStart lane : Int))

structure Operands (lane : Fin 6) (s : Arm64.State) : Prop where
  left : Reads s.mem (s.readReg64 .x1 + offset lane)
  right : Reads s.mem (s.readReg64 .x2 + offset lane)
  pool : Reads s.mem (constantAddr lane s)
  poolValue : readWords s.mem (constantAddr lane s) = modulusWords
  output : Writes s.mem (s.readReg64 .x0 + offset lane)
  leftCanonical : (readWords s.mem (s.readReg64 .x1 + offset lane)).value < modulus
  rightCanonical : (readWords s.mem (s.readReg64 .x2 + offset lane)).value < modulus

private theorem locate_effect (lane : Fin 6) (s : Arm64.State) :
    let out := runDecoded (locate lane) s
    Frame s out ∧ out.readReg64 .x16 = s.pc + BitVec.ofInt 64 (arm64ReferenceDelta - (phaseStart lane : Int) - 52) ∧
      inputWords out = inputWords s ∧ out.readReg64 .x15 = s.readReg64 .x15 := by
  fin_cases lane <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [locate, runDecoded, Arm64.execInstWithSvc, inputWords,
      Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
      Arm64.Reg.x8, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.lr]

private theorem phase_sequence (lane : Fin 6) (s : Arm64.State) : runDecoded (phase lane) s =
    runDecoded (stores lane) (runDecoded correction (runDecoded mask (runDecoded constants
      (runDecoded (locate lane) (runDecoded differences (runDecoded (inputs lane) s)))))) := by
  simp only [phase, List.append_assoc, run_append]

attribute [local irreducible] runDecoded

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
theorem phase_effect (lane : Fin 6) (s : Arm64.State) (ops : Operands lane s) :
    let a := readWords s.mem (s.readReg64 .x1 + offset lane)
    let b := readWords s.mem (s.readReg64 .x2 + offset lane)
    let out := runDecoded (phase lane) s
    out.mem = writeWords s.mem (s.readReg64 .x0 + offset lane) (subtractResidues a b) ∧
      out.sp = s.sp ∧ out.status = s.status := by
  let a := readWords s.mem (s.readReg64 .x1 + offset lane)
  let b := readWords s.mem (s.readReg64 .x2 + offset lane)
  let difference := subLimbs a b
  let loaded := runDecoded (inputs lane) s
  let subtracted := runDecoded differences loaded
  let addressed := runDecoded (locate lane) subtracted
  let copied := runDecoded constants addressed
  let masked := runDecoded mask copied
  let corrected := runDecoded correction masked
  obtain ⟨inputFrame, left, right, inputPC⟩ := inputs_effect lane s ops.left ops.right
  obtain ⟨subtractFrame, subtractedWords, flag, subtractPC⟩ := differences_effect loaded
  rw [left, right] at subtractedWords flag
  obtain ⟨locateFrame, address, locatedWords, locatedFlag⟩ := locate_effect lane subtracted
  have beforeCopy : Frame s addressed := (inputFrame.trans subtractFrame).trans locateFrame
  have pool : addressed.readReg64 .x16 = constantAddr lane s := by
    rw [address, subtractPC, inputPC]
    simp only [constantAddr, BitVec.add_assoc]
    congr 1
    fin_cases lane <;> decide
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
  have writable : Writes corrected.mem (corrected.readReg64 .x0 + offset lane) := by
    rw [frame.mem, frame.output]
    exact ops.output
  obtain ⟨memory, _, stack, live⟩ := stores_effect lane corrected writable
  dsimp only
  rw [phase_sequence]
  exact ⟨by rw [memory, frame.mem, frame.output, resultWords],
    stack.trans frame.stack, live.trans frame.status⟩

end Crypto.BlsFp6Sub.ARM64
