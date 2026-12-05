import Proofs.BlsFp12Mul.ARMStages
import Proofs.BlsFp12Mul.Copy

namespace Crypto.BlsFp12Mul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64
  (callerLeave addImm run_append leave_caller releaseLocals fragment_replay checkStraightLine_permitted)
open Crypto.BlsFp6Neg (fullRegion)
open Crypto.BlsFp12Conjugate (copyWords copied_outside slice_inside)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget copy_prefix Copied)
open Crypto.HMACSHA256.ARM64
  (frameMem writeWords_word writeWords_outside writeWords_canRead read64_eq_of_cells
    savedRegister restoreState restored_register)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

def atCopy (s : Arm64.State) := runDecoded copyArgs s
def afterCopy (s : Arm64.State) := runDecoded copy (atCopy s)
def completed (s : Arm64.State) := runDecoded (callerLeave 1152) (afterCopy s)

theorem high_valid {base : Word} (c : Invocation base) :
    (fullRegion ((layout c.cpu).result + 288#64)).Valid :=
  coefficient_valid c.resultValid 1

theorem high_inside {base : Word} (c : Invocation base) (p : Word) :
    (fullRegion ((layout c.cpu).result + 288#64)).Contains p →
      (whole (layout c.cpu).result).Contains p := coefficient_inside c.resultValid 1 p


theorem copy_arguments (s : Arm64.State) :
    pairSource (atCopy s) = s.sp + 576#64 ∧ pairTarget (atCopy s) = s.readReg64 .x19 + 288#64 ∧
    (atCopy s).sp = s.sp ∧ (atCopy s).mem = s.mem ∧ (atCopy s).status = s.status ∧ (atCopy s).pc = s.pc + 8#64 := by
  simp (config := {decide := true}) [atCopy, copyArgs, addImm, pairSource, pairTarget, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

private theorem copy_source_inside {base : Word} (c : Invocation base) (p : Word) :
    (Crypto.BlsFp12Conjugate.copiedRegion (workAt (layout c.cpu) 2) 36).Contains p →
      (workArea (layout c.cpu)).Contains p :=
  Crypto.BlsFp12Mul.work_inside (layout_valid c) 2 p

structure CopyEffects (start curr : Arm64.State) : Prop where
  memory : (afterCopy curr).mem = commit (layout start) curr.mem
  stack : (afterCopy curr).sp = curr.sp
  live : (afterCopy curr).status = curr.status
  pc : (afterCopy curr).pc = curr.pc + 152#64
  read : ∀ i : Fin 36, (atCopy curr).mem.canRead (pairSource (atCopy curr) + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true
  write : ∀ i : Fin 36, (atCopy curr).mem.canWrite (pairTarget (atCopy curr) + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true

theorem copy_to_result {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context base c.cpu s) (pointers : Pointers c.cpu s) :
    CopyEffects c.cpu s := by
  obtain ⟨pSrc, pDst, sp, mem, live, pc⟩ := copy_arguments s
  let l := layout c.cpu
  have src : pairSource (atCopy s) = workAt l 2 := by rw [pSrc, pointers.work]; rfl
  have dst : pairTarget (atCopy s) = l.result + 288#64 := pDst.trans (congrArg (· + 288#64) pointers.result)
  have read : ∀ i : Fin 36, (atCopy s).mem.canRead (pairSource (atCopy s) + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true := by
    intro i
    rw [mem, src]
    exact caller_region_read _ _ (work_valid (layout_valid c) 2)
      (fun p held => ctx.readable p 1 (c.readStack p (ARM64.work_inside c p (copy_source_inside c p held)))) _ _
      (by change _ ≤ 288; have := i.isLt; omega)
  have write : ∀ i : Fin 36, (atCopy s).mem.canWrite (pairTarget (atCopy s) + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true := by
    intro i
    rw [mem, dst]
    exact caller_region_write _ _ (high_valid c)
      (fun p held => write_ok ctx p 1 (c.writeResult p (high_inside c p held))) _ _
      (by change _ ≤ 288; have := i.isLt; omega)
  have result : Copied (atCopy s) (afterCopy s) 18 :=
    copy_prefix _ (dst.symm ▸ high_valid c) (src.symm ▸ work_valid (layout_valid c) 2)
      (.inr (by rw [dst, src]; exact fun p h => (layout_valid c).workOut p ⟨copy_source_inside c p h.2, high_inside c p h.1⟩)) read write 18 (by decide)
  have cells := result.memory
  rw [src, dst, mem] at cells
  refine ⟨cells, result.stack.trans sp, result.live.trans live, ?_, read, write⟩
  rw [result.pc, pc, BitVec.add_assoc]
  rfl

theorem parent_not_work {base : Word} (c : Invocation base) (p : Word)
    (held : (parent c.cpu).Contains p) : ¬(workArea (layout c.cpu)).Contains p := by
  intro hit
  rw [work_slice] at hit
  exact Crypto.BlsFp12Conjugate.slices_disjoint (stack c.cpu) 1248 1152 2400 96 c.stackValid
    (by decide) (by change 2400+96 ≤ 2496; decide) (by decide) (by decide) p ⟨hit, held⟩

theorem parent_not_child {base : Word} (c : Invocation base) (p : Word)
    (held : (parent c.cpu).Contains p) : ¬(layout c.cpu).child.Contains p := by
  intro hit
  exact Crypto.BlsFp12Conjugate.slices_disjoint (stack c.cpu) 0 1248 2400 96 c.stackValid
    (by decide) (by change 2400+96 ≤ 2496; decide) (by decide) (by decide) p ⟨hit, held⟩

structure Completed (start before out : Arm64.State) : Prop where
  value : out.mem = commit (layout start) before.mem
  pc : out.pc = start.readReg64 .lr
  sp : out.sp = start.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = start.readReg64 (savedRegister i.val)
  copying : CopyEffects start before
  frameAlignment : (releaseLocals (afterCopy before) 1152).spAligned = true
  frameRead : ∀ i : Fin 12, (releaseLocals (afterCopy before) 1152).mem.canRead
    ((releaseLocals (afterCopy before) 1152).sp + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true
  frameLink : (releaseLocals (afterCopy before) 1152).mem.read64
    ((releaseLocals (afterCopy before) 1152).sp + 8#64) = start.readReg64 .lr
  frameSP : (releaseLocals (afterCopy before) 1152).sp = start.sp - 96#64
  platform : out.readReg64 .x18 = before.readReg64 .x18 ∧
    out.vregs = before.vregs ∧ out.fpsr = before.fpsr ∧ out.tpidrEl0 = before.tpidrEl0

attribute [local irreducible] runDecoded

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7500000 in
theorem finish {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context base c.cpu s) (pointers : Pointers c.cpu s) (live : s.status = .Running)
    (saved : ∀ p, (parent c.cpu).Contains p → s.mem.cells p = (frameMem c.cpu 96#64).cells p) :
    Completed c.cpu s (completed s) := by
  have copied := copy_to_result c ctx pointers
  have memory := copied.memory
  have stack := copied.stack
  have running := copied.live
  let release := releaseLocals (afterCopy s) 1152
  have work : (afterCopy s).sp + (1152#12).zeroExtend 64 = c.cpu.sp - 96#64 := by
    rw [stack, pointers.work]
    change c.cpu.sp - 1248#64 + 1152#64 = _
    bv_omega
  have canRead (i : Fin 12) : (afterCopy s).mem.canRead
      ((afterCopy s).sp + (1152#12).zeroExtend 64 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true := by
    rw [work, memory]
    unfold commit copyWords
    apply writeWords_canRead
    rw [← parent_base]
    apply ctx.readable
    exact caller_region_read _ _ (parent_valid c) (fun p h => c.readStack p (parent_inside c p h)) _ _
      (by change _ ≤ 96; have := i.isLt; omega)
  have aligned : (((afterCopy s).sp + (1152#12).zeroExtend 64) &&& 15#64 == 0#64) = true := by
    rw [work, c.saveAligned]; decide
  have ret : completed s = restoreState release 96#64 :=
    leave_caller _ _ aligned canRead
  have words (i : Fin 12) :
      release.mem.read64 (release.sp + BitVec.ofNat 64 (8 * Fin.val i)) = c.cpu.readReg64 (savedRegister i.val) := by
    change (afterCopy s).mem.read64 ((afterCopy s).sp + (1152#12).zeroExtend 64 +
      BitVec.ofNat 64 (8 * Fin.val i)) = _
    rw [work]
    have same : (afterCopy s).mem.read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) =
      (frameMem c.cpu 96#64).read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) := by
      apply read64_eq_of_cells
      intro j
      rw [← parent_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      have inside := caller_region_contains_offset _ (parent_valid c) (8 * Fin.val i + j.val)
        (by change _ < 96; have := i.isLt; have := j.isLt; omega)
      rw [memory]
      exact (copied_outside _ _ _ 36 (high_valid c) _ (fun hit =>
        c.stackResult _ ⟨parent_inside c _ inside, high_inside c _ hit⟩)).trans (saved _ inside)
    rw [same, frameMem]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, copied, aligned, canRead, words 1, work, ?_⟩
  · rw [ret]; exact memory
  · rw [ret]; exact words 1
  · rw [ret]
    change (afterCopy s).sp + (1152#12).zeroExtend 64 + 96#64 = _
    rw [work, BitVec.sub_add_cancel]
  · rw [ret]; exact running.trans live
  · intro i
    rw [ret]
    exact (restored_register _ _ i).trans (words i)
  · have stable := decoded_register_frame (fun n => n == 18) (copyArgs ++ copy ++ callerLeave 1152) s
      (by decide +kernel)
    have exactOut : runDecoded (copyArgs ++ copy ++ callerLeave 1152) s = completed s := by
      rw [run_append, run_append]; rfl
    rw [exactOut] at stable
    exact ⟨stable.regs 18#5 (by decide), stable.vectors, stable.fpsr, stable.threadPointer⟩

end Crypto.BlsFp12Mul.ARM64
