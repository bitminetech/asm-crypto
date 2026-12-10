import Proofs.Ed25519Add.ARM64Load
import Proofs.X25519Add.ARM64Serial

namespace Crypto.Ed25519.Add.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Add (Words Words.bytes ofLE_words)
open Crypto.X25519.Add.ARM64 (leftWords rightWords)
open Crypto.X25519.Add (addLastCarry38 addCarry38 addLimbs final_field_reference RepresentsSum)
open Crypto.X25519.Add.ARM64 (sum finalFold readCarry scaleCarry sum_effect final_fold_effect)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem pure_frames (s : Arm64.State) :
    Frame s (runDecoded sum s) ∧ Frame s (runDecoded fold s) ∧ Frame s (runDecoded finalFold s) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [sum, fold, finalFold, readCarry, scaleCarry, runDecoded,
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
        (runDecoded finalFold (runDecoded fold (runDecoded sum (runDecoded loads s)))) := by
  simp only [program, List.append_assoc, run_append]

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem serial (s : Arm64.State) (ops : Operands s) :
    let a := readWords s.mem (s.readReg64 .x0)
    let b := readWords s.mem (s.readReg64 .x1)
    let answer := addLastCarry38 (addCarry38 (addLimbs a b))
    let out := runDecoded program s
    out.mem = storeWords s.mem (s.readReg64 .x2) answer ∧ out.pc = s.readReg64 .lr ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x0 = 0 ∧ RepresentsSum a.bytes b.bytes answer.bytes := by
  let loaded := runDecoded loads s
  let summed := runDecoded sum loaded
  let folded := runDecoded fold summed
  let result := runDecoded finalFold folded
  obtain ⟨baseFrame, left, right⟩ := load_effect s ops
  have added := sum_effect loaded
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
  refine ⟨?_, ret.trans frame.link, sp.trans frame.stack, status.trans frame.status, statusCode, final_field_reference _ _⟩
  change (runDecoded (stores ++ [.moveWide .W64 .MOVZ .x0 0#16 0, .ret .lr]) result).mem = _
  have exactWords : leftWords result = _ :=
    final.trans (congrArg addLastCarry38 (reduced.trans (congrArg addCarry38
      (added.trans (by rw [left, right])))))
  exact memory.trans ((congrArg (storeWords result.mem (result.readReg64 .x2)) exactWords).trans
    (by rw [frame.mem, frame.output]))

end Crypto.Ed25519.Add.ARM64
