import Proofs.BlsFp2NegStandard.ARMCode
import Proofs.BlsFp2NegStandard.Limbs
import Proofs.BlsFpNeg.ARM64Serial
import Proofs.BlsFpSub.ARMEffects

namespace Crypto.BlsFp2NegStandard.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.X25519.Add (Word)
open Crypto.X25519.Add.ARM64 (Frame)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.BlsFpNeg (Words negateWords modulusWords)
open Crypto.BlsFpNeg.ARM64 (testZero loadConstants difference mask
  inputWords outputWords readWords writeWords nthWord testZero_effect testZero_frame
  loadConstants_effect difference_effect mask_effect arithmetic_frames)
open Crypto.BlsFpSub.ARM64 (Reads Writes)

def constantAddr (upper : Bool) (s : Arm64.State) : Word :=
  s.pc + BitVec.ofInt 64 (arm64ReferenceDelta - (phaseStart upper : Int))

structure Operands (upper : Bool) (s : Arm64.State) : Prop where
  readable : Reads s.mem (s.readReg64 .x0 + offset upper)
  constantsReadable : Reads s.mem (constantAddr upper s)
  constantsMatch : readWords s.mem (constantAddr upper s) = modulusWords
  writable : Writes s.mem (s.readReg64 .x1 + offset upper)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
private theorem loads_effect (upper : Bool) (s : Arm64.State)
    (readable : Reads s.mem (s.readReg64 .x0 + offset upper)) :
    let out := runDecoded (loads upper) s
    Frame s out ∧ inputWords out = readWords s.mem (s.readReg64 .x0 + offset upper) ∧ out.pc = s.pc + 12 := by
  have h0 := readable 0
  have h1 := readable 1
  have h2 := readable 2
  have h3 := readable 3
  have h4 := readable 4
  have h5 := readable 5
  cases upper <;> simp (config := {decide := true}) [offset, Arm64.Reg.x0, BitVec.add_assoc] at h0 h1 h2 h3 h4 h5
    <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [loads, offset, runDecoded, inputWords, readWords, Arm64.execInstWithSvc,
      Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode, Arm64.State.writeReg, Arm64.Memory.readSized, Arm64.Reg.x1, Arm64.Reg.x0,
      Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.lr,
      BitVec.add_assoc, h0, h1, h2, h3, h4, h5]


set_option maxRecDepth 8192 in
private theorem locate_effect (upper : Bool) (s : Arm64.State) :
    let out := runDecoded (locate upper) s
    Frame s out ∧ out.readReg64 .x16 = s.pc + BitVec.ofInt 64 (arm64ReferenceDelta - (phaseStart upper : Int) - 40) ∧
      inputWords out = inputWords s ∧ out.readReg64 .x15 = s.readReg64 .x15 := by
  cases upper <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [locate, runDecoded, Arm64.execInstWithSvc, inputWords,
      Arm64.Reg.x1, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
      Arm64.Reg.x8, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.lr]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
private theorem stores_effect (upper : Bool) (s : Arm64.State)
    (write : Writes s.mem (s.readReg64 .x1 + offset upper)) :
    let out := runDecoded (stores upper) s
    out.mem = writeWords s.mem (s.readReg64 .x1 + offset upper) (outputWords s) ∧
      out.pc = s.pc + 12 ∧ out.sp = s.sp ∧ out.status = s.status := by
  have h0 := write 0
  have h1 := write 1
  have h2 := write 2
  have h3 := write 3
  have h4 := write 4
  have h5 := write 5
  cases upper <;> simp (config := {decide := true}) [offset, Arm64.Reg.x1, BitVec.add_assoc] at h0 h1 h2 h3 h4 h5
    <;> simp (config := {decide := true}) [stores, offset, writeWords, Crypto.HMACSHA256.ARM64.writeWords, nthWord,
    runDecoded, outputWords, Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.writeSized,
    Arm64.Reg.x1, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
    Arm64.Reg.x14, Arm64.Reg.lr, BitVec.add_assoc, h0, h1, h2, h3, h4, h5]

private theorem sequence (upper : Bool) (s : Arm64.State) : runDecoded (phase upper) s =
    runDecoded (stores upper) (runDecoded mask (runDecoded difference
      (runDecoded loadConstants (runDecoded (locate upper) (runDecoded testZero (runDecoded (loads upper) s)))))) := by
  simp only [phase, List.append_assoc, run_append]

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem phase_effect (upper : Bool) (s : Arm64.State) (ops : Operands upper s) :
    let input := readWords s.mem (s.readReg64 .x0 + offset upper)
    let output := negateWords input
    let out := runDecoded (phase upper) s
    out.mem = writeWords s.mem (s.readReg64 .x1 + offset upper) output ∧
      out.sp = s.sp ∧ out.status = s.status := by
  let loaded := runDecoded (loads upper) s
  let tested := runDecoded testZero loaded
  let addressed := runDecoded (locate upper) tested
  let constants := runDecoded loadConstants addressed
  let subtracted := runDecoded difference constants
  let masked := runDecoded mask subtracted
  obtain ⟨baseFrame, input, loadedPc⟩ := loads_effect upper s ops.readable
  obtain ⟨maskValue, testedWords⟩ := testZero_effect loaded
  obtain ⟨testedFrame, testedPc⟩ := testZero_frame loaded
  obtain ⟨locatedFrame, located, locatedInput, locatedMask⟩ := locate_effect upper tested
  have middleFrame := (baseFrame.trans testedFrame).trans locatedFrame
  have pool : addressed.readReg64 .x16 = constantAddr upper s := by
    rw [located, testedPc, loadedPc]
    simp only [constantAddr, BitVec.add_assoc]
    congr 1
    cases upper <;> decide
  have readable (i : Fin 6) : addressed.mem.canRead (addressed.readReg64 .x16 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [middleFrame.mem, pool]
    exact ops.constantsReadable i
  obtain ⟨constantFrame, copy, sameInput, sameMask⟩ := loadConstants_effect addressed readable
  obtain ⟨difference, keptMask⟩ := difference_effect constants
  have clear := mask_effect subtracted
  have frame : Frame s masked := (((middleFrame.trans constantFrame).trans (arithmetic_frames constants).1).trans
    (arithmetic_frames subtracted).2)
  have choice : masked.readReg64 .x1 = s.readReg64 .x1 := by
    have good (high : Bool) : (loads high ++ testZero ++ locate high ++ loadConstants ++ Crypto.BlsFpNeg.ARM64.difference ++ mask).all
        (Crypto.AES128CTR.ARM64.preservesRegisters (fun n => decide (n = 1))) = true := by
      cases high <;> decide +kernel
    have kept := (Crypto.AES128CTR.ARM64.decoded_register_frame _ _ s (good upper)).regs 1 (by decide)
    simpa only [List.append_assoc, run_append] using kept
  have writes (i : Fin 6) : masked.mem.canWrite (masked.readReg64 .x1 + offset upper + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [frame.mem, choice]
    exact ops.writable i
  have modulusRead : outputWords constants = modulusWords := by
    rw [copy, middleFrame.mem, pool]
    exact ops.constantsMatch
  have answer : outputWords masked = negateWords (readWords s.mem (s.readReg64 .x0 + offset upper)) := by
    rw [clear, difference, keptMask, sameMask, locatedMask, maskValue,
      modulusRead, sameInput, locatedInput, testedWords, input, negateWords]
  obtain ⟨memory, _, stack, live⟩ := stores_effect upper masked writes
  dsimp only
  rw [sequence]
  exact ⟨by rw [memory, frame.mem, choice, answer], stack.trans frame.stack, live.trans frame.status⟩

end Crypto.BlsFp2NegStandard.ARM64
