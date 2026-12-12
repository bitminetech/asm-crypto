import Proofs.KzgFrPow.ARMBody
import Proofs.KzgFrPow.ARMFinish

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word writeWords_canRead writeWords_outside read64_eq_of_cells)
open Crypto.Kzg.FrInverse.ARM64 (write_block)
open Crypto.P256.ModAdd.ARM64 (writeLimbs readLimbs wordAt)

theorem WholeBody.outputGrant {base : Word} {c : Invocation base} (body : WholeBody c) :
    OutputArea (bodyEnd c.cpu) := by
  let t := bodyEnd c.cpu
  have source : (⟨t.sp, 32⟩ : Region) = accumulatorRegion c.cpu := by
    change (⟨t.sp, 32⟩ : Region) = ⟨powerLocals c.cpu + 0#64, 32⟩
    rw [body.sp, BitVec.add_zero]
  have target : (⟨t.readReg64 .x19, 32⟩ : Region) = resultRegion c.cpu :=
    congrArg (fun p => (⟨p, 32⟩ : Region)) body.dest
  obtain ⟨_, walk⟩ := body.path
  refine ⟨source.symm ▸ c.sliceValid 0 32 (by decide), target.symm ▸ c.resultValid, ?_, ?_⟩
  · rw [source, target]
    intro p both
    exact c.stackResult p ⟨c.sliceInside 0 32 (by decide) p both.1, both.2⟩
  · rw [show t.readReg64 .x19 = _ from body.dest]
    apply write_block t.mem (resultRegion c.cpu) c.resultValid _ (by change 32 ≤ 32; decide)
    intro p member
    have granted := c.writeResult p member
    change t.mem.allPerm (fun q => q.w && !q.x) p 1 = true
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j fit
    rw [walk.keeps_permissions]
    exact (allPerm_true_iff _ _ _ _).mp granted j fit

theorem save_address (s : State) : (saveRegion s).base = s.sp - 96#64 := by
  change s.sp - 192#64 + 96#64 = _
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem kept_save {base : Word} {c : Invocation base} (body : WholeBody c)
    (i : Fin 12) (j : Fin 8) :
    (copiedResult (bodyEnd c.cpu)).mem.cells ((c.cpu.sp - 96#64) + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) =
      (frameMem c.cpu 96).cells ((c.cpu.sp - 96#64) + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  let pos := (c.cpu.sp - 96#64) + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have atOffset : pos = (saveRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val + j.val) := by
    rw [save_address, BitVec.ofNat_add, ← BitVec.add_assoc]
  have fits : 8 * i.val + j.val < 96 := by have := i.isLt; have := j.isLt; omega
  have saved : (saveRegion c.cpu).Contains pos := by
    rw [atOffset]
    exact caller_region_contains_offset _ (c.sliceValid 96 96 (by decide)) _ fits
  have stack := c.sliceInside 96 96 (by decide) _ saved
  have outsideOutput : ¬(resultRegion c.cpu).Contains pos := fun hit => c.stackResult _ ⟨stack, hit⟩
  have apart (off : Nat) (fit : off + 32 ≤ 96) :
      ¬(regionSlice (scratchRegion c.cpu) off 32).Contains pos := by
    intro hit
    exact regionSlices_disjoint (scratchRegion c.cpu) off 32 96 96 c.stackValid fit (by change 192 ≤ 192; decide) _ ⟨hit, saved⟩
  have locals : activeScratch (scanned c.cpu) = regionSlice (scratchRegion c.cpu) 0 96 := by
    obtain ⟨scan⟩ := c.scanResult
    change (⟨(scanned c.cpu).sp, 96⟩ : Region) = ⟨powerLocals c.cpu + 0#64, 96⟩
    rw [scan.stack, BitVec.add_zero]
  have outsideLocals : ¬(activeScratch (scanned c.cpu)).Contains pos := by
    rw [locals]
    intro hit
    exact regionSlices_disjoint (scratchRegion c.cpu) 0 96 96 96 c.stackValid (by decide) (by change 192 ≤ 192; decide) _ ⟨hit, saved⟩
  have noOutput := caller_outside_delta _ c.resultValid _ outsideOutput
  have noAcc := caller_outside_delta _ (c.sliceValid 0 32 (by decide)) _ (apart 0 (by decide))
  have noBase := caller_outside_delta _ (c.sliceValid 32 32 (by decide)) _ (apart 32 (by decide))
  have output := (output_copy body.state body.outputGrant).1
  change (copiedResult (bodyEnd c.cpu)).mem.cells pos = (frameMem c.cpu 96).cells pos
  rw [output, body.dest, writeLimbs, writeWords_outside _ _ _ _ _ noOutput, body.frame pos outsideLocals,
    c.initialMemory, writeLimbs, writeWords_outside _ _ _ _ _ noAcc,
    writeLimbs, writeWords_outside _ _ _ _ _ noBase]

theorem WholeBody.restoration {base : Word} {c : Invocation base} (body : WholeBody c) :
    Restoration c.cpu (released (copiedResult (bodyEnd c.cpu))) := by
  let s := c.cpu
  let t := bodyEnd s
  have output := output_copy body.state body.outputGrant
  have stack : (released (copiedResult t)).sp = s.sp - 96#64 := by
    change (copiedResult t).sp + 96#64 = _
    rw [output.2.1, body.sp]
    exact save_address s
  refine ⟨stack, ?_, ?_, ?_⟩
  · unfold State.spAligned
    rw [stack, c.savedAligned]
    rfl
  · intro i
    rw [stack]
    change (copiedResult t).mem.canRead _ _ = true
    rw [canRead_cells_eq (copiedResult t).mem (frameMem s 96) _ _
      (fun j fit => kept_save body i ⟨j, fit⟩)]
    apply writeWords_canRead
    rw [← save_address]
    exact caller_region_read _ (saveRegion s) (c.sliceValid 96 96 (by decide))
      (fun p hit => c.readStack p (c.sliceInside 96 96 (by decide) p hit)) _ _
      (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · intro i
    rw [stack]
    change (copiedResult t).mem.read64 _ = _
    have saved := read64_eq_of_cells ((s.sp - 96#64) + BitVec.ofNat 64 (8 * i.val)) (kept_save body i)
    exact saved.trans (writeWords_word s.mem (s.sp - 96#64) (fun j => s.readReg64 (savedRegister j)) 12
      i.val i.isLt (by decide))

end Crypto.Kzg.FrPow.ARM64
