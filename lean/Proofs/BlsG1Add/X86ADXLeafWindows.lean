import Proofs.BlsG1Add.X86ADXRunSite

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice_valid)

theorem result_read {base : Val} (c : Invocation base) (i : Fin 15) :
    CanRead (workSlot (layout c.cpu) i) c.authority :=
  fun p h => c.readStack p (work_inside c p (workSlot_inside (layout_valid c) i p h))

theorem result_write {base : Val} (c : Invocation base) (i : Fin 15) :
    CanWrite (workSlot (layout c.cpu) i) c.authority :=
  fun p h => c.writeStack p (work_inside c p (workSlot_inside (layout_valid c) i p h))

theorem result_pool {base : Val} (c : Invocation base) (i : Fin 15) (op : Crypto.BlsG1Double.Operation) :
    (workSlot (layout c.cpu) i).Disjoint (poolRegion base op) :=
  fun p h => c.stackPool op p ⟨work_inside c p (workSlot_inside (layout_valid c) i p h.1), h.2⟩

theorem spill_pool {base : Val} (c : Invocation base) (op : Crypto.BlsG1Double.Operation) :
    (layout c.cpu).spill.Disjoint (poolRegion base op) :=
  fun p h => c.stackPool op p ⟨spill_inside c p h.1, h.2⟩

theorem spill_operand {base : Val} (c : Invocation base) (op : Operand) :
    (layout c.cpu).spill.Disjoint (op.region (layout c.cpu)) := by
  have valid := layout_valid c
  cases op with
  | first i => exact fun p h => valid.spillInput false p ⟨h.1, inputSlot_inside valid false i p h.2⟩
  | second i => exact fun p h => valid.spillInput true p ⟨h.1, inputSlot_inside valid true i p h.2⟩
  | temporary i => exact fun p h => valid.spillWork p ⟨h.1, workSlot_inside valid i p h.2⟩

theorem call_slot_read {base : Val} (c : Invocation base) :
    CanRead (callSlot c.cpu) c.authority :=
  fun p h => c.readStack p (spill_inside c p (call_slot_inside c p h))

theorem call_slot_outside {base : Val} (c : Invocation base) (out : Fin 15) (j : Fin 8) :
    48 ≤ ((callSlot c.cpu).base + BitVec.ofNat 64 j.val - (workSlot (layout c.cpu) out).base).toNat := by
  apply caller_outside_delta _ (workSlot_valid (layout_valid c) out)
  intro overlap
  apply (layout_valid c).spillWork _
  exact ⟨call_slot_inside c _ (caller_region_contains_offset _ (call_slot_valid c) _ j.isLt),
    workSlot_inside (layout_valid c) out _ overlap⟩

theorem after_call_link {base : Val} (c : Invocation base) {stage : Stage} {before entered : Cpu} {off : Nat}
    (atLeaf : AtLeaf (layout c.cpu) stage entered)
    (mem : entered.mem = before.mem.writeSize .q (callSlot c.cpu).base (resume base off)) :
    entered.mem.readSize .q (entered.regs.get .rsp) = resume base off := by
  rw [atLeaf.stack, ← call_base, mem]
  exact readSize_writeSize_q _ _ _

end Crypto.BlsG1Add.Standard.X86_64.ADX
