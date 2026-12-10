import Proofs.X25519Add.ARM64Serial
import Proofs.Ed25519Freeze.ARM64Fold
import Proofs.X25519Add.FieldLayout
import Proofs.Poly1305.ARM64Init
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.AES128CTR.ARM64Registers
import Proofs.Poly1305.ARM64Scheduling
import Proofs.ARM64.ImportedABI
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.Freeze.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.X25519.Add (Words)
open Crypto.Poly1305.ARM64 (run_append)

open Crypto.X25519.Add.ARM64 (readWords storeWords)

structure Frame (s t : Arm64.State) : Prop where
  mem : t.mem = s.mem
  output : t.readReg64 .x1 = s.readReg64 .x1
  link : t.readReg64 .lr = s.readReg64 .lr
  stack : t.sp = s.sp
  status : t.status = s.status

theorem Frame.trans {a b c : Arm64.State} (ab : Frame a b) (bc : Frame b c) : Frame a c :=
  ⟨bc.mem.trans ab.mem, bc.output.trans ab.output, bc.link.trans ab.link,
    bc.stack.trans ab.stack, bc.status.trans ab.status⟩

structure Operands (s : Arm64.State) : Prop where
  left : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  writable : ∀ i : Fin 4, s.mem.canWrite (s.readReg64 .x1 + BitVec.ofNat 64 (i.val * 8)) 8 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem load_effect (s : Arm64.State) (ops : Operands s) :
    let out := runDecoded loads s
    Frame s out ∧ outputWords out = readWords s.mem (s.readReg64 .x0) ∧
      out.readReg64 .x14 = 19 := by
  have a0 := ops.left 0
  have a1 := ops.left 1
  have a2 := ops.left 2
  have a3 := ops.left 3
  simp (config := {decide := true}) [Arm64.Reg.x0] at a0 a1 a2 a3
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [loads, runDecoded, outputWords, readWords,
      Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execMoveWide, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.writeReg,
      Arm64.Memory.readSized, Arm64.Reg.x1, Arm64.Reg.x1, Arm64.Reg.x9, Arm64.Reg.x10,
      Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x14, Arm64.Reg.lr, BitVec.add_assoc, a0, a1, a2, a3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem pure_frames (s : Arm64.State) :
    Frame s (runDecoded fold s) ∧ Frame s (runDecoded addOffset s) ∧ Frame s (runDecoded select s) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [fold, addOffset, select, runDecoded, Arm64.execInstWithSvc,
      Arm64.execBitfield, Arm64.evalBitfield, Arm64.execLogicalImm, Arm64.evalLogical,
      Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execAddSubImm, Arm64.execAddSubCarry,
      Arm64.evalAddSub, Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.State.readReg,
      Arm64.State.writeReg, Arm64.Reg.x1, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
      Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17, Arm64.Reg.lr]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem return_effect (s : Arm64.State)
    (writable : ∀ i : Fin 4, s.mem.canWrite (s.readReg64 .x1 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    let out := runDecoded (stores ++ [.moveWide .W64 .MOVZ .x0 0 0, .ret .lr]) s
    out.mem = storeWords s.mem (s.readReg64 .x1) (outputWords s) ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x0 = 0 := by
  have h0 := writable 0
  have h1 := writable 1
  have h2 := writable 2
  have h3 := writable 3
  simp (config := {decide := true}) [Arm64.Reg.x1] at h0 h1 h2 h3
  simp (config := {decide := true}) [stores, storeWords, runDecoded, outputWords,
    Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.execStp, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.Memory.writeSized, Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
    Arm64.Reg.x12, Arm64.Reg.lr, BitVec.add_assoc, h0, h1, h2, h3]

private theorem sequence (s : Arm64.State) :
    runDecoded program s =
      runDecoded (stores ++ [.moveWide .W64 .MOVZ .x0 0 0, .ret .lr])
        (runDecoded select (runDecoded addOffset (runDecoded fold (runDecoded fold (runDecoded loads s))))) := by
  simp only [program, List.append_assoc, run_append]

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem serial (s : Arm64.State) (ops : Operands s) :
    let input := readWords s.mem (s.readReg64 .x0)
    let answer := reduceWords input
    let out := runDecoded program s
    out.mem = storeWords s.mem (s.readReg64 .x1) answer ∧ out.pc = s.readReg64 .lr ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x0 = 0 ∧ Canonical input.bytes answer.bytes := by
  let loaded := runDecoded loads s
  let first := runDecoded fold loaded
  let second := runDecoded fold first
  let moved := runDecoded addOffset second
  let chosen := runDecoded select moved
  obtain ⟨base, loadedWords, constant⟩ := load_effect s ops
  obtain ⟨firstWords, firstConstant⟩ := fold_effect loaded constant
  have foldedWords := (fold_effect first firstConstant).1
  have movedWords := addOffset_effect second
  have chosenWords := select_effect moved
  have frame : Frame s chosen :=
    ((((base.trans (pure_frames loaded).1).trans (pure_frames first).1).trans
      (pure_frames second).2.1).trans (pure_frames moved).2.2)
  have writable (i : Fin 4) :
      chosen.mem.canWrite (chosen.readReg64 .x1 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [frame.mem, frame.output]
    exact ops.writable i
  obtain ⟨memory, ret, sp, status, zero⟩ := return_effect chosen writable
  have answer : outputWords chosen = reduceWords (readWords s.mem (s.readReg64 .x0)) := by
    rw [chosenWords, movedWords.1, movedWords.2, foldedWords, firstWords, loadedWords, reduceWords]
  dsimp only
  rw [sequence s]
  refine ⟨?_, ret.trans frame.link, sp.trans frame.stack, status.trans frame.status, zero, canonical_words _⟩
  change (runDecoded (stores ++ [.moveWide .W64 .MOVZ .x0 0 0, .ret .lr]) chosen).mem = _
  exact memory.trans ((congrArg (storeWords chosen.mem (chosen.readReg64 .x1)) answer).trans
    (by rw [frame.mem, frame.output]))

end Crypto.Ed25519.Freeze.ARM64
