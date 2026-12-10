import Proofs.BlsFp2SignBit.ARMStandardSelect
import Proofs.BlsFp2SignBit.ARMStandardEntry
import Proofs.BlsFpCanonical.ARMReturn
import Proofs.BlsFpSignBit.ARMStandardFinish

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (restoreCode restoreState return_code restored_register savedRegister
  writeWords_word writeWords_canRead)
open Crypto.BlsFpCanonical.ARM64 (FrameRestored)

structure SelectGrants (s : State) : Prop where
  upper : TableReads s.mem (s.readReg64 .x20 + 48#64)
  aligned : s.spAligned = true
  lowerSign : s.mem.canRead (s.sp + 96#64) 8 = true
  upperSign : s.mem.canRead (s.sp + 104#64) 8 = true
  out : s.mem.canWrite (s.readReg64 .x19) 8 = true

def signValue (s : State) : Word :=
  if (readWords s.mem (s.readReg64 .x20 + 48#64)).orReduce = 0#64 then s.mem.read64 (s.sp + 96#64)
  else s.mem.read64 (s.sp + 104#64)

structure SelectResult (s : State) : Prop where
  memory : (selected s).mem = s.mem.write64 (s.readReg64 .x19) (signValue s)
  stack : (selected s).sp = s.sp
  pc : (selected s).pc = s.pc + 64#64
  status : (selected s).status = s.status

set_option maxRecDepth 12000 in
theorem select_effect (s : State) (g : SelectGrants s) : SelectResult s := by
  have scannedFacts := scan_effect s g.upper
  have aligned : (scanned s).spAligned = true := by
    unfold State.spAligned
    rw [scannedFacts.stack]
    exact g.aligned
  have emitted := emit_effect (scanned s) aligned
    (by rw [scannedFacts.stack, scannedFacts.memory]; exact g.lowerSign)
    (by rw [scannedFacts.stack, scannedFacts.memory]; exact g.upperSign)
    (by rw [scannedFacts.memory, scannedFacts.output]; exact g.out)
  have split : selected s = runDecoded emitCode (scanned s) := by
    rw [selected, select_split, run_append]
    rfl
  constructor
  · rw [split, emitted.memory, scannedFacts.memory, scannedFacts.output, scannedFacts.reduced, scannedFacts.stack]
    rfl
  · rw [split, emitted.stack, scannedFacts.stack]
  · rw [split, emitted.pc, scannedFacts.pc, BitVec.add_assoc]
    rfl
  · rw [split, emitted.status, scannedFacts.status]

theorem selection_result (s : State) (low high : Words)
    (input : readWords s.mem (s.readReg64 .x20 + 48#64) = high)
    (lowSign : s.mem.read64 (s.sp + 96#64) = Crypto.BlsFpSignBit.reference low.bytes)
    (highSign : s.mem.read64 (s.sp + 104#64) = Crypto.BlsFpSignBit.reference high.bytes)
    (validLow : low.value < modulus) (validHigh : high.value < modulus) :
    signValue s = reference low.bytes high.bytes := by
  rw [signValue, input, lowSign, highSign]
  exact select_word low high validLow validHigh

def finished (s : State) : State := runDecoded returnCode (selected s)

set_option maxHeartbeats 3000000 in
theorem finish_frame (initial s : State) (g : SelectGrants s)
    (sub : s.sp = initial.sp - 112#64)
    (read : ∀ i : Fin 12, (selected s).mem.canRead ((selected s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (saved : ∀ i : Fin 12, (selected s).mem.read64 ((selected s).sp + BitVec.ofNat 64 (8 * i.val)) =
      initial.readReg64 (savedRegister i.val)) : FrameRestored initial (selected s) (finished s) := by
  have effect := select_effect s g
  have aligned : (selected s).spAligned = true := by
    unfold State.spAligned
    rw [effect.stack]
    exact g.aligned
  let mark := Crypto.BlsFpSignBit.ARM64.StandardCall.marked (selected s)
  have markAligned : mark.spAligned = true := aligned
  have markRead : ∀ i : Fin 12, mark.mem.canRead (mark.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := read
  have restore : finished s = restoreState mark 112#64 := by
    unfold finished returnCode
    rw [run_append, Crypto.BlsFpSignBit.ARM64.StandardCall.marked_effect]
    exact return_code _ _ markAligned markRead
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [restore]
    change (selected s).mem.read64 ((selected s).sp + 8#64) = initial.readReg64 .lr
    exact saved 1
  · rw [restore]
    change (selected s).sp + 112#64 = initial.sp
    rw [effect.stack, sub, BitVec.sub_add_cancel]
  · rw [restore]; rfl
  · rw [restore]; rfl
  · intro i
    rw [restore, restored_register]
    exact saved i

set_option maxHeartbeats 3000000 in
theorem finish_status (s : State) (aligned : (selected s).spAligned = true)
    (read : ∀ i : Fin 12, (selected s).mem.canRead ((selected s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (finished s).readReg64 .x0 = 0 := by
  let mark := Crypto.BlsFpSignBit.ARM64.StandardCall.marked (selected s)
  have markAligned : mark.spAligned = true := aligned
  have markRead : ∀ i : Fin 12, mark.mem.canRead (mark.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := read
  have restore : finished s = restoreState mark 112#64 := by
    unfold finished returnCode
    rw [run_append, Crypto.BlsFpSignBit.ARM64.StandardCall.marked_effect]
    exact return_code _ _ markAligned markRead
  rw [restore]
  dsimp only [mark]
  simp (config := { decide := true }) [restoreState, Crypto.HMACSHA256.ARM64.restoreRegs,
    Crypto.BlsFpSignBit.ARM64.StandardCall.marked, Arm64.Reg.x0, Arm64.Reg.x19, Arm64.Reg.x20,
    Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25, Arm64.Reg.x26,
    Arm64.Reg.x27, Arm64.Reg.x28, Arm64.Reg.x29, Arm64.Reg.lr, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

end Crypto.BlsFp2SignBit.ARM64.StandardCall
