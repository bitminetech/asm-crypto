import Proofs.BlsFp12MulLine.ARMStages

namespace Crypto.BlsFp12MulLine.ARM64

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

def completed (s : Arm64.State) := runDecoded (callerLeave 1344) s

theorem parent_not_work {base : Word} (c : Invocation base) (p : Word)
    (held : (parent c.cpu).Contains p) : ¬((layout c.cpu).workRegion).Contains p := by
  intro hit
  rw [work_slice] at hit
  exact Crypto.BlsFp12Conjugate.slices_disjoint (stack c.cpu) 384 1344 1728 96 c.stackValid
    (by decide) (by change 1728+96 ≤ 1824; decide) (by decide) (by decide) p ⟨hit, held⟩

theorem parent_not_child {base : Word} (c : Invocation base) (p : Word)
    (held : (parent c.cpu).Contains p) : ¬(layout c.cpu).child.Contains p := by
  intro hit
  exact Crypto.BlsFp12Conjugate.slices_disjoint (stack c.cpu) 0 384 1728 96 c.stackValid
    (by decide) (by change 1728+96 ≤ 1824; decide) (by decide) (by decide) p ⟨hit, held⟩

structure Completed (start before out : Arm64.State) : Prop where
  value : out.mem = before.mem
  pc : out.pc = start.readReg64 .lr
  sp : out.sp = start.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = start.readReg64 (savedRegister i.val)
  frameAlignment : (releaseLocals before 1344).spAligned = true
  frameRead : ∀ i : Fin 12, (releaseLocals before 1344).mem.canRead
    ((releaseLocals before 1344).sp + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true
  frameLink : (releaseLocals before 1344).mem.read64
    ((releaseLocals before 1344).sp + 8#64) = start.readReg64 .lr
  frameSP : (releaseLocals before 1344).sp = start.sp - 96#64
  platform : out.readReg64 .x18 = before.readReg64 .x18 ∧
    out.vregs = before.vregs ∧ out.fpsr = before.fpsr ∧ out.tpidrEl0 = before.tpidrEl0

attribute [local irreducible] runDecoded

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7500000 in
theorem finish {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context base c.cpu s) (pointers : Pointers c.cpu s) (live : s.status = .Running)
    (saved : ∀ p, (parent c.cpu).Contains p → s.mem.cells p = (frameMem c.cpu 96#64).cells p) :
    Completed c.cpu s (completed s) := by
  let release := releaseLocals s 1344
  have work : s.sp + (1344#12).zeroExtend 64 = c.cpu.sp - 96#64 := by
    rw [pointers.work]
    change c.cpu.sp - 1440#64 + 1344#64 = _
    bv_omega
  have canRead (i : Fin 12) : s.mem.canRead
      (s.sp + (1344#12).zeroExtend 64 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true := by
    rw [work]
    rw [← parent_base]
    apply ctx.readable
    exact caller_region_read _ _ (parent_valid c) (fun p h => c.readStack p (parent_inside c p h)) _ _
      (by change _ ≤ 96; have := i.isLt; omega)
  have aligned : ((s.sp + (1344#12).zeroExtend 64) &&& 15#64 == 0#64) = true := by
    rw [work, c.saveAligned]; decide
  have ret : completed s = restoreState release 96#64 :=
    leave_caller _ _ aligned canRead
  have words (i : Fin 12) :
      release.mem.read64 (release.sp + BitVec.ofNat 64 (8 * Fin.val i)) = c.cpu.readReg64 (savedRegister i.val) := by
    change s.mem.read64 (s.sp + (1344#12).zeroExtend 64 +
      BitVec.ofNat 64 (8 * Fin.val i)) = _
    rw [work]
    have same : s.mem.read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) =
      (frameMem c.cpu 96#64).read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) := by
      apply read64_eq_of_cells
      intro j
      rw [← parent_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      have inside := caller_region_contains_offset _ (parent_valid c) (8 * Fin.val i + j.val)
        (by change _ < 96; have := i.isLt; have := j.isLt; omega)
      exact saved _ inside
    rw [same, frameMem]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, aligned, canRead, words 1, work, ?_⟩
  · rw [ret]; rfl
  · rw [ret]; exact words 1
  · rw [ret]
    change s.sp + (1344#12).zeroExtend 64 + 96#64 = _
    rw [work, BitVec.sub_add_cancel]
  · rw [ret]; exact live
  · intro i
    rw [ret]
    exact (restored_register _ _ i).trans (words i)
  · have stable := decoded_register_frame (fun n => n == 18) (callerLeave 1344) s (by decide +kernel)
    exact ⟨stable.regs 18#5 (by decide), stable.vectors, stable.fpsr, stable.threadPointer⟩

end Crypto.BlsFp12MulLine.ARM64
