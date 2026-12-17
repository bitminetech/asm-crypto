import Proofs.BlsG2Uncompress.PointMemory
import Proofs.BlsG2Uncompress.ARMStoreOne
import Proofs.BlsG2Uncompress.ARMExit

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read caller_region_write runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFpNeg (FieldElement ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.ARM64 (frameMem)
open EthLib.Base.ByteOrder (toLE toLE_ofLE)
open Crypto.BlsG2Add.ARM64 (CopyReady)

def localPoint (s : State) : Region := regionSlice (frame s) 1328 288

theorem local_point_base (s : State) : (localPoint s).base = workingStack s := by
  change (xArea s).base = _
  exact x_base s

private theorem copy_ready {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 0x218) (ctx : Context base c.cpu s) :
    CopyReady s s.sp (s.readReg64 .x20) 18 := by
  have source : copiedRegion s.sp (2 * 18) = localPoint c.cpu := by
    change (⟨s.sp, 288⟩ : Region) = ⟨(localPoint c.cpu).base, 288⟩
    rw [cur.stack, local_point_base]
  have target : copiedRegion (s.readReg64 .x20) (2 * 18) = output c.cpu := by
    change (⟨s.readReg64 .x20, 288⟩ : Region) = _
    rw [cur.outputPointer]
    rfl
  have valid := local_valid c 1328 288 (by decide)
  refine ⟨source.symm ▸ valid, target.symm ▸ c.outputValid, ?_, ?_, ?_⟩
  · rw [source, target]
    exact fun p ⟨dst, src⟩ => c.stackOutput p ⟨local_inside c 1328 288 (by decide) src, dst⟩
  · intro i
    rw [cur.stack, ← local_point_base]
    exact caller_region_read _ _ valid
      (fun p h => ctx.read p (c.readFrame p (local_inside c 1328 288 (by decide) h))) _ _
      (by change 8 * i.val + 8 ≤ 288; have bound := i.isLt; omega)
  · intro i
    rw [cur.outputPointer]
    exact caller_region_write _ _ c.outputValid (fun p h => ctx.write p (c.writeOutput p h)) _ _
      (by change 8 * i.val + 8 ≤ 288; have bound := i.isLt; omega)

private theorem slice_copy_checked : Checked 0x218 (slice 0x218 0x2b0) := by decide +kernel

private def keepPointers (i : Nat) : Bool := i == 19 || i == 20 || i == 21

structure PointStored (base : Address) (origin before out : State) : Prop where
  cursor : Cursor base origin out 0x2b0
  value : BlsG2Double.readPoint out.mem (output origin).base = BlsG2Double.readPoint before.mem (workingStack origin)
  outside : ∀ p, ¬(output origin).Contains p → out.mem.cells p = before.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3700000 in
theorem emit_point_traced {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 0x218) (ctx : Context base c.cpu s) :
    ∃ out, LinkedExecution (imageAt base) s (pointCopyEvents s.pc s.sp (s.readReg64 .x20)) out ∧
      PointStored base c.cpu s out := by
  have done := copy_point s (copy_ready c cur ctx)
  obtain ⟨_, replay, run⟩ := wrapper_segment slice_copy_checked cur.pc (ctx.loaded .wrapper) (done.live.trans cur.live)
  have seen := (Crypto.BlsG2Neg.ARM64.replay_observes replay).trans (point_observations s (copy_ready c cur ctx))
  rw [seen] at run
  have saved := decoded_register_frame keepPointers (slice 0x218 0x2b0) s (by decide +kernel)
  refine ⟨_, run, ⟨⟨?_, done.stack.trans cur.stack, (saved.regs 19 (by decide)).trans cur.inputPointer,
    (saved.regs 20 (by decide)).trans cur.outputPointer, (saved.regs 21 (by decide)).trans cur.header,
    done.live.trans cur.live⟩, ?_, ?_⟩⟩
  · rw [done.pc, cur.pc, BitVec.add_assoc]
    rfl
  · rw [done.memory, ← cur.outputPointer, copy_point_value, cur.stack]
  · intro p away
    apply done.outside
    change ¬(⟨s.readReg64 .x20, 288⟩ : Region).Contains p
    rw [cur.outputPointer]
    exact away

#print axioms local_point_base
#print axioms emit_point_traced

end Crypto.BlsG2Uncompress.ARM64
