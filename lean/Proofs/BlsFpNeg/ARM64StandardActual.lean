import Proofs.BlsFpNeg.ARM64StandardArithmetic
import Proofs.X25519Add.ARM64Serial
import Proofs.BlsFpNeg.ARM64StandardPrefix
import Proofs.BlsFpNeg.EthLibAdapter

namespace Crypto.BlsFpNeg.ARM64.Standard.Actual

open Crypto.BlsFpNeg Crypto.BlsFpNeg.ARM64.Standard

open Crypto.ARM64.Imported (runDecoded)
open Crypto.X25519.Add (Word)
open Crypto.X25519.Add.ARM64 (Frame)
open Crypto.Poly1305.ARM64 (run_append)

def program : List Arm64.Instr :=
  loads ++ testZero ++ locate ++ loadConstants ++ difference ++ mask ++ stores ++
    [.moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

theorem decoded_exact :
    (Crypto.BlsFpNeg.StandardImage.arm64Instructions.drop 3).mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

def readWords (m : Arm64.Memory) (base : Word) : Words :=
  ⟨m.read64 base, m.read64 (base + 8), m.read64 (base + 16),
    m.read64 (base + 24), m.read64 (base + 32), m.read64 (base + 40)⟩

def nthWord (w : Words) (i : Nat) : Word :=
  match i with
  | 0 => w.w0
  | 1 => w.w1
  | 2 => w.w2
  | 3 => w.w3
  | 4 => w.w4
  | _ => w.w5

def writeWords (m : Arm64.Memory) (base : Word) (w : Words) : Arm64.Memory :=
  Crypto.HMACSHA256.ARM64.writeWords m base (nthWord w) 6

def constantAddr (s : Arm64.State) : Word := s.pc + BitVec.ofNat 64 arm64ModulusOffset

structure Operands (s : Arm64.State) : Prop where
  readable : ∀ i : Fin 6, s.mem.canRead (s.readReg64 .x1 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  constantsReadable : ∀ i : Fin 6, s.mem.canRead (constantAddr s + BitVec.ofNat 64 (i.val * 8)) 8 = true
  constantsMatch : readWords s.mem (constantAddr s) = modulusWords
  writable : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem loads_effect (s : Arm64.State) (ops : Operands s) :
    let out := runDecoded loads s
    Frame s out ∧ inputWords out = readWords s.mem (s.readReg64 .x1) ∧ out.pc = s.pc + 12 := by
  have h0 := ops.readable 0
  have h1 := ops.readable 1
  have h2 := ops.readable 2
  have h3 := ops.readable 3
  have h4 := ops.readable 4
  have h5 := ops.readable 5
  simp (config := {decide := true}) [Arm64.Reg.x1] at h0 h1 h2 h3 h4 h5
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [loads, runDecoded, inputWords, readWords, Arm64.execInstWithSvc,
      Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode, Arm64.State.writeReg, Arm64.Memory.readSized, Arm64.Reg.x0, Arm64.Reg.x1,
      Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.lr,
      BitVec.add_assoc, h0, h1, h2, h3, h4, h5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7100000 in
theorem loadConstants_effect (s : Arm64.State)
    (readable : ∀ i : Fin 6, s.mem.canRead (s.readReg64 .x16 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    let out := runDecoded loadConstants s
    Frame s out ∧ outputWords out = readWords s.mem (s.readReg64 .x16) ∧
      inputWords out = inputWords s ∧ out.readReg64 .x15 = s.readReg64 .x15 := by
  have h0 := readable 0
  have h1 := readable 1
  have h2 := readable 2
  have h3 := readable 3
  have h4 := readable 4
  have h5 := readable 5
  simp (config := {decide := true}) [Arm64.Reg.x16] at h0 h1 h2 h3 h4 h5
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [loadConstants, runDecoded, inputWords, outputWords, readWords,
      Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.writeReg, Arm64.Memory.readSized,
      Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14,
      Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.lr, BitVec.add_assoc, h0, h1, h2, h3, h4, h5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9500000 in
theorem testZero_frame (s : Arm64.State) : Frame s (runDecoded testZero s) ∧ (runDecoded testZero s).pc = s.pc + 28 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp (config := {decide := true}) [testZero, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
      Arm64.Reg.x8, Arm64.Reg.x15, Arm64.Reg.lr, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem locate_effect (s : Arm64.State) :
    let out := runDecoded locate s
    Frame s out ∧ out.readReg64 .x16 = s.pc + (BitVec.ofNat 64 (arm64ModulusOffset - 40)) ∧
      inputWords out = inputWords s ∧ out.readReg64 .x15 = s.readReg64 .x15 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [locate, runDecoded, Arm64.execInstWithSvc, inputWords,
      Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
      Arm64.Reg.x8, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.lr]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem arithmetic_frames (s : Arm64.State) :
    Frame s (runDecoded difference s) ∧ Frame s (runDecoded mask s) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [difference, mask, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.execLogicalShift, Arm64.evalLogical,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x9,
      Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.lr]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem stores_effect (s : Arm64.State)
    (write : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    let out := runDecoded (stores ++ [.moveWide .W64 .MOVZ .x0 0 0, .ret .lr]) s
    out.mem = writeWords s.mem (s.readReg64 .x0) (outputWords s) ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x0 = 0#64 := by
  have h0 := write 0
  have h1 := write 1
  have h2 := write 2
  have h3 := write 3
  have h4 := write 4
  have h5 := write 5
  simp (config := {decide := true}) [Arm64.Reg.x0] at h0 h1 h2 h3 h4 h5
  simp (config := {decide := true}) [stores, writeWords, Crypto.HMACSHA256.ARM64.writeWords, nthWord,
    runDecoded, outputWords, Arm64.execInstWithSvc, Arm64.execStp, Arm64.execMoveWide, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.writeSized,
    Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
    Arm64.Reg.x14, Arm64.Reg.lr, BitVec.add_assoc, h0, h1, h2, h3, h4, h5]
  all_goals simp [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem sequence (s : Arm64.State) : runDecoded program s =
    runDecoded (stores ++ [.moveWide .W64 .MOVZ .x0 0 0, .ret .lr]) (runDecoded mask (runDecoded difference
      (runDecoded loadConstants (runDecoded locate (runDecoded testZero (runDecoded loads s)))))) := by
  simp only [program, List.append_assoc, run_append]

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem serial (s : Arm64.State) (ops : Operands s)
    (valid : (readWords s.mem (s.readReg64 .x1)).value < modulus) :
    let input := readWords s.mem (s.readReg64 .x1)
    let output := negateWords input
    let out := runDecoded program s
    out.mem = writeWords s.mem (s.readReg64 .x0) output ∧ out.pc = s.readReg64 .lr ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x0 = 0#64 ∧ Result input.bytes output.bytes := by
  let loaded := runDecoded loads s
  let tested := runDecoded testZero loaded
  let addressed := runDecoded locate tested
  let constants := runDecoded loadConstants addressed
  let subtracted := runDecoded difference constants
  let masked := runDecoded mask subtracted
  obtain ⟨baseFrame, input, loadedPc⟩ := loads_effect s ops
  obtain ⟨maskValue, testedWords⟩ := testZero_effect loaded
  obtain ⟨testedFrame, testedPc⟩ := testZero_frame loaded
  obtain ⟨locatedFrame, located, locatedInput, locatedMask⟩ := locate_effect tested
  have middleFrame := (baseFrame.trans testedFrame).trans locatedFrame
  have pool : addressed.readReg64 .x16 = constantAddr s := by
    rw [located, testedPc, loadedPc]
    simp only [constantAddr, BitVec.add_assoc]
    rfl
  have readable (i : Fin 6) : addressed.mem.canRead (addressed.readReg64 .x16 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [middleFrame.mem, pool]
    exact ops.constantsReadable i
  obtain ⟨constantFrame, copy, sameInput, sameMask⟩ := loadConstants_effect addressed readable
  obtain ⟨difference, keptMask⟩ := difference_effect constants
  have clear := mask_effect subtracted
  have frame : Frame s masked := (((middleFrame.trans constantFrame).trans (arithmetic_frames constants).1).trans
    (arithmetic_frames subtracted).2)
  have writes (i : Fin 6) : masked.mem.canWrite (masked.readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [frame.mem, frame.output]
    exact ops.writable i
  have modulusRead : outputWords constants = modulusWords := by
    rw [copy, middleFrame.mem, pool]
    exact ops.constantsMatch
  have answer : outputWords masked = negateWords (readWords s.mem (s.readReg64 .x1)) := by
    rw [clear, difference, keptMask, sameMask, locatedMask, maskValue,
      modulusRead, sameInput, locatedInput, testedWords, input, negateWords]
  obtain ⟨memory, ret, stack, live, status⟩ := stores_effect masked writes
  dsimp only
  rw [sequence]
  refine ⟨?_, ret.trans frame.link, stack.trans frame.stack, live.trans frame.status, status, negateWords_reference _ valid⟩
  change (runDecoded (stores ++ [.moveWide .W64 .MOVZ .x0 0 0, .ret .lr]) masked).mem = _
  rw [memory, frame.mem, frame.output, answer]

def fullCode : List Arm64.Instr := entryMoves ++ program

theorem full_decoded_exact :
    Crypto.BlsFpNeg.StandardImage.arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some fullCode := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem entry_serial (s : Arm64.State) (ops : Operands (runDecoded entryMoves s))
    (valid : (readWords s.mem (s.readReg64 .x0)).value < modulus) :
    let input := readWords s.mem (s.readReg64 .x0)
    let out := runDecoded fullCode s
    out.mem = writeWords s.mem (s.readReg64 .x1) (negateWords input) ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.readReg64 .x0 = 0#64 ∧ (negateWords input).value = ethlibReference input.bytes := by
  obtain ⟨out0, out1, link, mem, stack, live, _⟩ := prefix_effect s
  have bounded : (readWords (runDecoded entryMoves s).mem
      ((runDecoded entryMoves s).readReg64 .x1)).value < modulus := by
    rw [mem, out1]; exact valid
  have core := serial (runDecoded entryMoves s) ops bounded
  simp only [fullCode, run_append]
  rw [out0, out1, link, mem, stack, live] at core
  exact ⟨core.1, core.2.1, core.2.2.1, core.2.2.2.1, core.2.2.2.2.1,
    negateWords_ethlib _ valid⟩

#print axioms entry_serial
end Crypto.BlsFpNeg.ARM64.Standard.Actual
