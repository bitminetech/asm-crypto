import Proofs.X25519MulA24.ARM64Arithmetic
import Proofs.X25519Add.ARM64Serial

namespace Crypto.X25519.MulA24.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append mul mulHigh adc)
open Crypto.X25519.Add (Words Words.bytes addLastCarry38)
open Crypto.X25519.Add.ARM64 (readWords leftWords storeWords)

structure Frame (s t : Arm64.State) : Prop where
  mem : t.mem = s.mem
  output : t.readReg64 .x1 = s.readReg64 .x1
  link : t.readReg64 .lr = s.readReg64 .lr
  stack : t.sp = s.sp
  status : t.status = s.status

theorem Frame.trans {a b c : Arm64.State} (ab : Frame a b) (bc : Frame b c) : Frame a c :=
  ⟨bc.mem.trans ab.mem, bc.output.trans ab.output, bc.link.trans ab.link,
    bc.stack.trans ab.stack, bc.status.trans ab.status⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem return_effect (s : Arm64.State)
    (writable : ∀ i : Fin 4, s.mem.canWrite (s.readReg64 .x1 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    let out := runDecoded (stores ++ returnCode) s
    out.mem = storeWords s.mem (s.readReg64 .x1) (leftWords s) ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x0 = 0 := by
  have h0 := writable 0
  have h1 := writable 1
  have h2 := writable 2
  have h3 := writable 3
  simp (config := {decide := true}) [Arm64.Reg.x1] at h0 h1 h2 h3
  simp (config := {decide := true}) [stores, returnCode, storeWords, Arm64.execMoveWide, Arm64.State.readReg, Arm64.Reg.x0, runDecoded, leftWords,
    Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.writeReg,
    Arm64.Memory.writeSized, Arm64.Reg.x1, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5,
    Arm64.Reg.x6, Arm64.Reg.lr, BitVec.add_assoc, h0, h1, h2, h3]

structure Operands (s : Arm64.State) : Prop where
  readable : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  writable : ∀ i : Fin 4, s.mem.canWrite (s.readReg64 .x1 + BitVec.ofNat 64 (i.val * 8)) 8 = true

set_option maxRecDepth 8192 in
theorem loads_effect (s : Arm64.State) (ops : Operands s) :
    let out := runDecoded loads s
    Frame s out ∧ leftWords out = readWords s.mem (s.readReg64 .x0) := by
  have h0 := ops.readable 0
  have h1 := ops.readable 1
  have h2 := ops.readable 2
  have h3 := ops.readable 3
  simp (config := {decide := true}) [Arm64.Reg.x0] at h0 h1 h2 h3
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp (config := {decide := true}) [loads, runDecoded, leftWords, readWords,
      Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.writeReg, Arm64.Memory.readSized,
      Arm64.Reg.x1, Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
      Arm64.Reg.lr, BitVec.add_assoc, h0, h1, h2, h3]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 11000000 in
private theorem pure_frames (s : Arm64.State) :
    Frame s (runDecoded products s) ∧ Frame s (runDecoded columns s) ∧
    Frame s (runDecoded firstFold s) ∧ Frame s (runDecoded lastFold s) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [products, columns, firstFold, lastFold, runDecoded, mul, mulHigh, adc,
      Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.execDataProc3, Arm64.execLogicalShift, Arm64.evalLogical,
      Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.execCondSelect, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x1, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5,
      Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x9, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
      Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17, Arm64.Reg.lr]

private theorem sequence (s : Arm64.State) :
    runDecoded program s =
      runDecoded (stores ++ returnCode)
        (runDecoded lastFold (runDecoded firstFold (runDecoded columns (runDecoded products (runDecoded loads s))))) := by
  simp only [program, List.append_assoc, run_append]

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem serial (s : Arm64.State) (ops : Operands s) :
    let input := readWords s.mem (s.readReg64 .x0)
    let answer := result input
    let out := runDecoded program s
    out.mem = storeWords s.mem (s.readReg64 .x1) answer ∧ out.pc = s.readReg64 .lr ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x0 = 0 ∧ RepresentsScale input.bytes answer.bytes := by
  let loaded := runDecoded loads s
  let productsOut := runDecoded products loaded
  let wide := runDecoded columns productsOut
  let first := runDecoded firstFold wide
  let last := runDecoded lastFold first
  obtain ⟨loadFrame, input⟩ := loads_effect s ops
  have prodEq := products_effect loaded
  have cols := columns_effect productsOut
  let a := readWords s.mem (s.readReg64 .x0)
  have wideEq : (leftWords wide, wide.readReg64 .x7) = scaleLimbs a :=
    cols.trans ((congrArg assemble (prodEq.trans (congrArg multiplyWords input))).trans (assemble_scale a))
  obtain ⟨foldEq, fact⟩ := first_fold_effect wide
  have folded : (leftWords first, first.pstate.c) = reduceWide (scaleLimbs a) :=
    foldEq.trans (congrArg reduceWide wideEq)
  have words : leftWords last = result a :=
    (last_fold_effect first fact).trans (congrArg addLastCarry38 folded)
  have pureFrame : Frame s last :=
    ((((loadFrame.trans (pure_frames loaded).1).trans (pure_frames productsOut).2.1).trans
      (pure_frames wide).2.2.1).trans (pure_frames first).2.2.2)
  have writableResult (i : Fin 4) :
      last.mem.canWrite (last.readReg64 .x1 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [pureFrame.mem, pureFrame.output]
    exact ops.writable i
  obtain ⟨mem, ret, sp, status, ok⟩ := return_effect last writableResult
  dsimp only
  rw [sequence s]
  refine ⟨?_, ret.trans pureFrame.link, sp.trans pureFrame.stack, status.trans pureFrame.status, ok, result_reference a⟩
  exact mem.trans ((congrArg (storeWords last.mem (last.readReg64 .x1)) words).trans
    (by rw [pureFrame.mem, pureFrame.output]))

end Crypto.X25519.MulA24.ARM64
