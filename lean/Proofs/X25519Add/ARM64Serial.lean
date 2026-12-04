import Proofs.X25519Add.ARM64Arithmetic
import Proofs.X25519Add.FieldLayout
import Proofs.Poly1305.ARM64Init
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.AES128CTR.ARM64Registers
import Proofs.Poly1305.ARM64Scheduling
import Proofs.ARM64.ImportedABI
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.X25519.Add.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)

def readWords (m : Arm64.Memory) (base : BitVec 64) : Words :=
  ⟨m.read64 base, m.read64 (base + 8), m.read64 (base + 16), m.read64 (base + 24)⟩

def storeWords (m : Arm64.Memory) (base : BitVec 64) (w : Words) : Arm64.Memory :=
  (((m.write64 base w.low).write64 (base + 8) w.midLow).write64 (base + 16) w.midHigh).write64
    (base + 24) w.high

structure Operands (s : Arm64.State) : Prop where
  left : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x1 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  right : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x2 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  writable : ∀ i : Fin 4, s.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true

structure Frame (s t : Arm64.State) : Prop where
  mem : t.mem = s.mem
  output : t.readReg64 .x0 = s.readReg64 .x0
  link : t.readReg64 .lr = s.readReg64 .lr
  stack : t.sp = s.sp
  status : t.status = s.status

theorem Frame.trans {a b c : Arm64.State} (ab : Frame a b) (bc : Frame b c) : Frame a c :=
  ⟨bc.mem.trans ab.mem, bc.output.trans ab.output, bc.link.trans ab.link,
    bc.stack.trans ab.stack, bc.status.trans ab.status⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem load_effect (s : Arm64.State) (ops : Operands s) :
    let out := runDecoded loads s
    Frame s out ∧ leftWords out = readWords s.mem (s.readReg64 .x1) ∧
      rightWords out = readWords s.mem (s.readReg64 .x2) := by
  have a0 := ops.left 0
  have a1 := ops.left 1
  have a2 := ops.left 2
  have a3 := ops.left 3
  have b0 := ops.right 0
  have b1 := ops.right 1
  have b2 := ops.right 2
  have b3 := ops.right 3
  simp (config := {decide := true}) [Arm64.Reg.x1, Arm64.Reg.x2] at a0 a1 a2 a3 b0 b1 b2 b3
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [loads, runDecoded, leftWords, rightWords, readWords,
      Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.writeReg, Arm64.Memory.readSized,
      Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
      Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.lr, BitVec.add_assoc,
      a0, a1, a2, a3, b0, b1, b2, b3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem pure_frames (s : Arm64.State) :
    Frame s (runDecoded sum s) ∧ Frame s (runDecoded fold s) ∧ Frame s (runDecoded finalFold s) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [sum, fold, finalFold, readCarry, scaleCarry, runDecoded,
      Arm64.execInstWithSvc, Arm64.execCondSelect, Arm64.execMoveWide, Arm64.execDataProc3,
      Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.State.readReg,
      Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
      Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.lr]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem return_effect (s : Arm64.State)
    (writable : ∀ i : Fin 4, s.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    let out := runDecoded (stores ++ [.ret .lr]) s
    out.mem = storeWords s.mem (s.readReg64 .x0) (leftWords s) ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status := by
  have h0 := writable 0
  have h1 := writable 1
  have h2 := writable 2
  have h3 := writable 3
  simp (config := {decide := true}) [Arm64.Reg.x0] at h0 h1 h2 h3
  simp (config := {decide := true}) [stores, storeWords, runDecoded, leftWords,
    Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.writeReg,
    Arm64.Memory.writeSized, Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5,
    Arm64.Reg.x6, Arm64.Reg.lr, BitVec.add_assoc, h0, h1, h2, h3]

private theorem sequence (s : Arm64.State) :
    runDecoded program s =
      runDecoded (stores ++ [.ret .lr])
        (runDecoded finalFold (runDecoded fold (runDecoded sum (runDecoded loads s)))) := by
  simp only [program, List.append_assoc, run_append]

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem serial (s : Arm64.State) (ops : Operands s) :
    let a := readWords s.mem (s.readReg64 .x1)
    let b := readWords s.mem (s.readReg64 .x2)
    let answer := addLastCarry38 (addCarry38 (addLimbs a b))
    let out := runDecoded program s
    out.mem = storeWords s.mem (s.readReg64 .x0) answer ∧ out.pc = s.readReg64 .lr ∧
      out.sp = s.sp ∧ out.status = s.status ∧ RepresentsSum a.bytes b.bytes answer.bytes := by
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
      result.mem.canWrite (result.readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [frame.mem, frame.output]
    exact ops.writable i
  obtain ⟨memory, ret, sp, status⟩ := return_effect result writableResult
  dsimp only
  rw [sequence s]
  refine ⟨?_, ret.trans frame.link, sp.trans frame.stack, status.trans frame.status, final_field_reference _ _⟩
  change (runDecoded (stores ++ [.ret .lr]) result).mem = _
  have exactWords : leftWords result = _ :=
    final.trans (congrArg addLastCarry38 (reduced.trans (congrArg addCarry38
      (added.trans (by rw [left, right])))))
  exact memory.trans ((congrArg (storeWords result.mem (result.readReg64 .x0)) exactWords).trans
    (by rw [frame.mem, frame.output]))

end Crypto.X25519.Add.ARM64
