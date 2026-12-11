import Proofs.KzgFrNeg.ARM64Arithmetic
import Proofs.X25519Add.ARM64Serial

namespace Crypto.KzgFrNeg.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.X25519.Add (Word)
private structure Frame (s out : Arm64.State) : Prop where
  mem : out.mem = s.mem
  output : out.readReg64 .x1 = s.readReg64 .x1
  link : out.readReg64 .lr = s.readReg64 .lr
  stack : out.sp = s.sp
  status : out.status = s.status

private theorem Frame.trans {s t u : Arm64.State} (a : Frame s t) (b : Frame t u) : Frame s u :=
  ⟨b.mem.trans a.mem, b.output.trans a.output, b.link.trans a.link,
    b.stack.trans a.stack, b.status.trans a.status⟩
open Crypto.Poly1305.ARM64 (run_append)

abbrev readWords := Crypto.X25519.Add.ARM64.readWords

def nthWord (w : Words) : Nat → Word
  | 0 => w.low
  | 1 => w.midLow
  | 2 => w.midHigh
  | _ => w.high

def writeWords (m : Arm64.Memory) (base : Word) (w : Words) : Arm64.Memory :=
  Crypto.HMACSHA256.ARM64.writeWords m base (nthWord w) 4

def constantAddr (s : Arm64.State) : Word := s.pc + BitVec.ofNat 64 arm64ModulusOffset

structure Operands (s : Arm64.State) : Prop where
  readable : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  constantsReadable : ∀ i : Fin 4, s.mem.canRead (constantAddr s + BitVec.ofNat 64 (i.val * 8)) 8 = true
  constantsMatch : readWords s.mem (constantAddr s) = modulusWords
  writable : ∀ i : Fin 4, s.mem.canWrite (s.readReg64 .x1 + BitVec.ofNat 64 (i.val * 8)) 8 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem loads_effect (s : Arm64.State) (ops : Operands s) :
    let out := runDecoded loads s
    Frame s out ∧ inputWords out = readWords s.mem (s.readReg64 .x0) ∧ out.pc = s.pc + 8 := by
  have h0 := ops.readable 0
  have h1 := ops.readable 1
  have h2 := ops.readable 2
  have h3 := ops.readable 3
  simp (config := {decide := true}) [Arm64.Reg.x0] at h0 h1 h2 h3
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [loads, runDecoded, inputWords, readWords, Crypto.X25519.Add.ARM64.readWords, Arm64.execInstWithSvc,
      Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode, Arm64.State.writeReg, Arm64.Memory.readSized, Arm64.Reg.x0, Arm64.Reg.x1,
      Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.lr,
      BitVec.add_assoc, h0, h1, h2, h3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7100000 in
theorem loadConstants_effect (s : Arm64.State)
    (readable : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x12 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    let out := runDecoded loadConstants s
    Frame s out ∧ outputWords out = readWords s.mem (s.readReg64 .x12) ∧
      inputWords out = inputWords s ∧ out.readReg64 .x11 = s.readReg64 .x11 := by
  have h0 := readable 0
  have h1 := readable 1
  have h2 := readable 2
  have h3 := readable 3
  simp (config := {decide := true}) [Arm64.Reg.x12] at h0 h1 h2 h3
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [loadConstants, runDecoded, inputWords, outputWords, readWords, Crypto.X25519.Add.ARM64.readWords,
      Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.writeReg, Arm64.Memory.readSized,
      Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14,
      Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.lr, BitVec.add_assoc, h0, h1, h2, h3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9500000 in
theorem testZero_frame (s : Arm64.State) : Frame s (runDecoded testZero s) ∧ (runDecoded testZero s).pc = s.pc + 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp (config := {decide := true}) [testZero, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
      Arm64.Reg.x8, Arm64.Reg.x11, Arm64.Reg.lr, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem locate_effect (s : Arm64.State) :
    let out := runDecoded locate s
    Frame s out ∧ out.readReg64 .x12 = s.pc + (BitVec.ofNat 64 (arm64ModulusOffset - 28)) ∧
      inputWords out = inputWords s ∧ out.readReg64 .x11 = s.readReg64 .x11 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [locate, runDecoded, Arm64.execInstWithSvc, inputWords,
      Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
      Arm64.Reg.x8, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.lr]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem arithmetic_frames (s : Arm64.State) :
    Frame s (runDecoded difference s) ∧ Frame s (runDecoded mask s) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [difference, mask, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.execLogicalShift, Arm64.evalLogical,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x9,
      Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.lr]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem stores_effect (s : Arm64.State)
    (write : ∀ i : Fin 4, s.mem.canWrite (s.readReg64 .x1 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    let out := runDecoded (stores ++ [clearStatus, .ret .lr]) s
    out.mem = writeWords s.mem (s.readReg64 .x1) (outputWords s) ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x0 = 0 := by
  have h0 := write 0
  have h1 := write 1
  have h2 := write 2
  have h3 := write 3
  simp (config := {decide := true}) [Arm64.Reg.x1] at h0 h1 h2 h3
  simp (config := {decide := true}) [stores, clearStatus, writeWords, Crypto.HMACSHA256.ARM64.writeWords, nthWord,
    runDecoded, outputWords, Arm64.execInstWithSvc, Arm64.execStp, Arm64.execMoveWide, Arm64.State.writeReg, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.writeSized,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
    Arm64.Reg.x14, Arm64.Reg.lr, BitVec.add_assoc, h0, h1, h2, h3]

private theorem sequence (s : Arm64.State) : runDecoded program s =
    runDecoded (stores ++ [clearStatus, .ret .lr]) (runDecoded mask (runDecoded difference
      (runDecoded loadConstants (runDecoded locate (runDecoded testZero (runDecoded loads s)))))) := by
  simp only [program, List.append_assoc, run_append]

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem serial (s : Arm64.State) (ops : Operands s)
    (valid : (readWords s.mem (s.readReg64 .x0)).value < modulus) :
    let input := readWords s.mem (s.readReg64 .x0)
    let output := negateWords input
    let out := runDecoded program s
    out.mem = writeWords s.mem (s.readReg64 .x1) output ∧ out.pc = s.readReg64 .lr ∧
      out.sp = s.sp ∧ out.status = s.status ∧ Result input.bytes output.bytes ∧ out.readReg64 .x0 = 0 := by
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
  have pool : addressed.readReg64 .x12 = constantAddr s := by
    rw [located, testedPc, loadedPc]
    simp only [constantAddr, BitVec.add_assoc]
    rfl
  have readable (i : Fin 4) : addressed.mem.canRead (addressed.readReg64 .x12 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [middleFrame.mem, pool]
    exact ops.constantsReadable i
  obtain ⟨constantFrame, copy, sameInput, sameMask⟩ := loadConstants_effect addressed readable
  obtain ⟨difference, keptMask⟩ := difference_effect constants
  have clear := mask_effect subtracted
  have frame : Frame s masked := (((middleFrame.trans constantFrame).trans (arithmetic_frames constants).1).trans
    (arithmetic_frames subtracted).2)
  have writes (i : Fin 4) : masked.mem.canWrite (masked.readReg64 .x1 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [frame.mem, frame.output]
    exact ops.writable i
  have modulusRead : outputWords constants = modulusWords := by
    rw [copy, middleFrame.mem, pool]
    exact ops.constantsMatch
  have answer : outputWords masked = negateWords (readWords s.mem (s.readReg64 .x0)) := by
    rw [clear, difference, keptMask, sameMask, locatedMask, maskValue,
      modulusRead, sameInput, locatedInput, testedWords, input, negateWords]
  obtain ⟨memory, ret, stack, live, status⟩ := stores_effect masked writes
  dsimp only
  rw [sequence]
  refine ⟨?_, ret.trans frame.link, stack.trans frame.stack, live.trans frame.status, negateWords_reference _ valid, status⟩
  change (runDecoded (stores ++ [clearStatus, .ret .lr]) masked).mem = _
  rw [memory, frame.mem, frame.output, answer]

end Crypto.KzgFrNeg.ARM64
