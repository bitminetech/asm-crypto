import Proofs.BlsG1Uncompress.ARMNegCopy
import Proofs.BlsG1Uncompress.ARMBytes
import Proofs.BlsG1Uncompress.ARMLocalMemory

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.ARM64
open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation caller_region_read caller_region_write runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG2Add.ARM64 (CopyReady)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

private theorem copy_decodes : Checked 0x170 (slice 0x170 0x190) := by decide +kernel
private def keepPointers (i : Nat) : Bool := i == 19 || i == 20 || i == 21

private theorem copy_ready {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 0x170) (ctx : Context base c.cpu s) :
    CopyReady s (s.sp + 48#64) (negCopyDest s) 3 := by
  have src : copiedRegion (s.sp + 48#64) (2 * 3) = yArea c.cpu := by
    change (⟨s.sp + 48#64, 48⟩ : Region) = ⟨(yArea c.cpu).base, 48⟩
    rw [cur.stack, y_base]
  have dst : copiedRegion (negCopyDest s) (2 * 3) = rhsArea c.cpu := by
    change (⟨negCopyDest s, 48⟩ : Region) = ⟨(rhsArea c.cpu).base, 48⟩
    rw [negCopyDest, cur.stack, rhs_base]
    rfl
  refine ⟨src.symm ▸ local_valid c 1184 48 (by decide), dst.symm ▸ local_valid c 1280 48 (by decide), ?_, ?_, ?_⟩
  · rw [dst, src]
    exact fun p both => local_disjoint c 1184 48 1280 48 (by decide) (by decide) p both.symm
  · intro i
    have point : s.sp + 48#64 = (yArea c.cpu).base := by rw [cur.stack, y_base]
    rw [point]
    exact caller_region_read s.mem _ (local_valid c 1184 48 (by decide))
      (fun p h => ctx.read p (c.readFrame p (local_inside c 1184 48 (by decide) h))) _ _
      (by change 8 * i.val + 8 ≤ 48; have bound := i.isLt; omega)
  · intro i
    have point : negCopyDest s = (rhsArea c.cpu).base := by rw [negCopyDest, cur.stack, rhs_base]; rfl
    rw [point]
    exact caller_region_write s.mem _ (local_valid c 1280 48 (by decide))
      (fun p h => ctx.write p (c.writeFrame p (local_inside c 1280 48 (by decide) h))) _ _
      (by change 8 * i.val + 8 ≤ 48; have bound := i.isLt; omega)

structure NegCopied (base : Address) (origin before out : State) : Prop where
  cursor : Cursor base origin out CallSite.negate.start
  context : Context base origin out
  value : readWords out.mem (rhsArea origin).base = readWords before.mem (yArea origin).base
  frame : ∀ p, ¬(rhsArea origin).Contains p → out.mem.cells p = before.mem.cells p

theorem prepare_neg_copy {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 0x170) (ctx : Context base c.cpu s) :
    ∃ out, LinkedExecution (imageAt base) s (copyNegEvents (base + 0x170#64) (workingStack c.cpu)) out ∧
      NegCopied base c.cpu s out := by
  let out := runDecoded (slice 0x170 0x190) s
  have ready := copy_ready c cur ctx
  have copied := copy_neg s ready
  obtain ⟨events, replay, path⟩ := wrapper_segment copy_decodes cur.pc (ctx.loaded .wrapper) (copied.live.trans cur.live)
  have trace : events = copyNegEvents (base + 0x170#64) (workingStack c.cpu) := by
    rw [Crypto.BlsG2Neg.ARM64.replay_observes replay, neg_copy_events s ready, cur.pc, cur.stack]
  have dst : negCopyDest s = (rhsArea c.cpu).base := by rw [negCopyDest, cur.stack, rhs_base]; rfl
  have src : s.sp + 48#64 = (yArea c.cpu).base := by rw [cur.stack, y_base]
  have stays (p : Address) (away : ¬(rhsArea c.cpu).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply copied.outside p
    change ¬(⟨negCopyDest s, 48⟩ : Region).Contains p
    rw [dst]
    exact away
  have actual : LinkedExecution (imageAt base) s (copyNegEvents (base + 0x170#64) (workingStack c.cpu)) out := trace ▸ path
  have next : Context base c.cpu out := ctx.advance actual
    (fun p h => stays p (fun inside => c.separated p (.inr (local_inside c 1280 48 (by decide) inside)) (.inl h)))
    (fun p ⟨kind, h⟩ => stays p (fun inside => c.separated p (.inr (local_inside c 1280 48 (by decide) inside)) (.inr (.inr ⟨kind, h⟩))))
  have regs := decoded_register_frame keepPointers (slice 0x170 0x190) s (by decide +kernel)
  refine ⟨out, actual, ⟨⟨?_, copied.stack.trans cur.stack, (regs.regs 19 (by decide)).trans cur.inputPointer,
    (regs.regs 20 (by decide)).trans cur.outputPointer, (regs.regs 21 (by decide)).trans cur.header,
    copied.live.trans cur.live⟩, next, ?_, stays⟩⟩
  · rw [copied.pc, cur.pc, BitVec.add_assoc]
    rfl
  · rw [copied.memory, dst, src]
    exact copied_field _ _ _

end Crypto.BlsG1Uncompress.ARM64
