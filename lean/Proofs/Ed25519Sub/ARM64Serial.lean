import Proofs.Ed25519Sub.ARM64Load
import Proofs.Curve25519Sub.ARM64Serial

namespace Crypto.Ed25519.Sub.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Add (Words Words.bytes ofLE_words)
open Crypto.X25519.Add.ARM64 (leftWords rightWords)
open Crypto.Curve25519Sub (subLastBorrow38 subBorrow38 subLimbs final_arithmetic)
open Crypto.Curve25519Sub.ARM64 (difference finalFold readBorrow scaleBorrow difference_effect final_fold_effect)
open Crypto.Reference.Curve25519Sub (RepresentsDifference foldedDifference_reference)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem pure_frames (s : Arm64.State) :
    Frame s (runDecoded difference s) ∧ Frame s (runDecoded fold s) ∧ Frame s (runDecoded finalFold s) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [difference, fold, finalFold, readBorrow, scaleBorrow, runDecoded,
      Arm64.execInstWithSvc, Arm64.execCondSelect, Arm64.execMoveWide, Arm64.execDataProc3,
      Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.State.readReg,
      Arm64.State.writeReg, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
      Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.lr]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem return_effect (s : Arm64.State)
    (writable : ∀ i : Fin 4, s.mem.canWrite (s.readReg64 .x2 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    let out := runDecoded (stores ++ [.moveWide .W64 .MOVZ .x0 0#16 0, .ret .lr]) s
    out.mem = storeWords s.mem (s.readReg64 .x2) (leftWords s) ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x0 = 0 := by
  have h0 := writable 0
  have h1 := writable 1
  have h2 := writable 2
  have h3 := writable 3
  simp (config := {decide := true}) [Arm64.Reg.x2] at h0 h1 h2 h3
  simp (config := {decide := true}) [stores, storeWords, runDecoded, leftWords,
    Arm64.execInstWithSvc, Arm64.execStp, Arm64.execMoveWide, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.writeReg,
    Arm64.Memory.writeSized, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5,
    Arm64.Reg.x6, Arm64.Reg.lr, BitVec.add_assoc, h0, h1, h2, h3]

private theorem sequence (s : Arm64.State) :
    runDecoded program s =
      runDecoded (stores ++ [.moveWide .W64 .MOVZ .x0 0#16 0, .ret .lr])
        (runDecoded finalFold (runDecoded fold (runDecoded difference (runDecoded loads s)))) := by
  simp only [program, List.append_assoc, run_append]

private theorem serial_reference (a b : Words) :
    RepresentsDifference a.bytes b.bytes
      (subLastBorrow38 (subBorrow38 (subLimbs a b))).bytes := by
  have agrees := (foldedDifference_reference a.bytes b.bytes).2
  rw [RepresentsDifference, ofLE_words, final_arithmetic, ← ofLE_words a, ← ofLE_words b]
  exact agrees

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem serial (s : Arm64.State) (ops : Operands s) :
    let a := readWords s.mem (s.readReg64 .x0)
    let b := readWords s.mem (s.readReg64 .x1)
    let answer := subLastBorrow38 (subBorrow38 (subLimbs a b))
    let out := runDecoded program s
    out.mem = storeWords s.mem (s.readReg64 .x2) answer ∧ out.pc = s.readReg64 .lr ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x0 = 0 ∧ RepresentsDifference a.bytes b.bytes answer.bytes := by
  let loaded := runDecoded loads s
  let summed := runDecoded difference loaded
  let folded := runDecoded fold summed
  let result := runDecoded finalFold folded
  obtain ⟨baseFrame, left, right⟩ := load_effect s ops
  have added := difference_effect loaded
  obtain ⟨reduced, mask⟩ := fold_effect summed
  have final := final_fold_effect folded mask
  have frame : Frame s result :=
    ((baseFrame.trans (pure_frames loaded).1).trans (pure_frames summed).2.1).trans
      (pure_frames folded).2.2
  have writableResult (i : Fin 4) :
      result.mem.canWrite (result.readReg64 .x2 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [frame.mem, frame.output]
    exact ops.writable i
  obtain ⟨memory, ret, sp, status, statusCode⟩ := return_effect result writableResult
  dsimp only
  rw [sequence s]
  refine ⟨?_, ret.trans frame.link, sp.trans frame.stack, status.trans frame.status, statusCode, serial_reference _ _⟩
  change (runDecoded (stores ++ [.moveWide .W64 .MOVZ .x0 0#16 0, .ret .lr]) result).mem = _
  have exactWords : leftWords result = _ :=
    final.trans (congrArg subLastBorrow38 (reduced.trans (congrArg subBorrow38
      (added.trans (by rw [left, right])))))
  exact memory.trans ((congrArg (storeWords result.mem (result.readReg64 .x2)) exactWords).trans
    (by rw [frame.mem, frame.output]))

end Crypto.Ed25519.Sub.ARM64
