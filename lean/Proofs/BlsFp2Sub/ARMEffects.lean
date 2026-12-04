import Proofs.BlsFp2Sub.ARMCode
import Proofs.BlsFp2Sub.Limbs
import Proofs.BlsFp2Add.ARMEffects

namespace Crypto.BlsFp2Sub.ARM64

open Crypto.X25519.Add (Word)
open Crypto.X25519.Add.ARM64 (Frame)
open Crypto.BlsFpNeg (modulus modulusWords subLimbs)
open Crypto.BlsFpNeg.ARM64 (inputWords outputWords readWords writeWords)
open Crypto.BlsFpSub (subtractResidues correction_value)
open Crypto.BlsFpSub.ARM64 (Reads Writes differences differences_effect constants constants_effect
  mask mask_effect correction correction_effect)
open Crypto.BlsFp2Add.ARM64 (offset inputs inputs_effect stores stores_effect)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)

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

private theorem locate_effect (high : Bool) (s : Arm64.State) :
    let out := runDecoded (locate high) s
    Frame s out ∧ out.readReg64 .x16 = s.pc + BitVec.ofInt 64 (arm64ReferenceDelta - (phaseStart high : Int) - 52) ∧
      inputWords out = inputWords s ∧ out.readReg64 .x15 = s.readReg64 .x15 := by
  cases high <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [locate, runDecoded, Arm64.execInstWithSvc, inputWords,
      Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
      Arm64.Reg.x8, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.lr]

private theorem phase_sequence (high : Bool) (s : Arm64.State) : runDecoded (phase high) s =
    runDecoded (stores high) (runDecoded correction (runDecoded mask (runDecoded constants
      (runDecoded (locate high) (runDecoded differences (runDecoded (inputs high) s)))))) := by
  simp only [phase, List.append_assoc, run_append]

attribute [local irreducible] runDecoded

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
theorem phase_effect (high : Bool) (s : Arm64.State) (ops : Operands high s) :
    let a := readWords s.mem (s.readReg64 .x1 + offset high)
    let b := readWords s.mem (s.readReg64 .x2 + offset high)
    let out := runDecoded (phase high) s
    out.mem = writeWords s.mem (s.readReg64 .x0 + offset high) (subtractResidues a b) ∧
      out.sp = s.sp ∧ out.status = s.status := by
  let a := readWords s.mem (s.readReg64 .x1 + offset high)
  let b := readWords s.mem (s.readReg64 .x2 + offset high)
  let difference := subLimbs a b
  let loaded := runDecoded (inputs high) s
  let subtracted := runDecoded differences loaded
  let addressed := runDecoded (locate high) subtracted
  let copied := runDecoded constants addressed
  let masked := runDecoded mask copied
  let corrected := runDecoded correction masked
  obtain ⟨inputFrame, left, right, inputPC⟩ := inputs_effect high s ops.left ops.right
  obtain ⟨subtractFrame, subtractedWords, flag, subtractPC⟩ := differences_effect loaded
  rw [left, right] at subtractedWords flag
  obtain ⟨locateFrame, address, locatedWords, locatedFlag⟩ := locate_effect high subtracted
  have beforeCopy : Frame s addressed := (inputFrame.trans subtractFrame).trans locateFrame
  have pool : addressed.readReg64 .x16 = constantAddr high s := by
    rw [address, subtractPC, inputPC]
    simp only [constantAddr, BitVec.add_assoc]
    congr 1
    cases high <;> decide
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
  have writable : Writes corrected.mem (corrected.readReg64 .x0 + offset high) := by
    rw [frame.mem, frame.output]
    exact ops.output
  obtain ⟨memory, _, stack, live⟩ := stores_effect high corrected writable
  dsimp only
  rw [phase_sequence]
  exact ⟨by rw [memory, frame.mem, frame.output, resultWords],
    stack.trans frame.stack, live.trans frame.status⟩

end Crypto.BlsFp2Sub.ARM64
