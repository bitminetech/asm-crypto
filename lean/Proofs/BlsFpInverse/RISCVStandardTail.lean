import Proofs.BlsFpInverse.RISCVStandardReturn
import Proofs.Poly1305.RISCV64MacFinish

namespace Crypto.BlsFpInverse.RISCV64.Standard

open Crypto.BlsFpInverse.Standard

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (ChunkPacked RAMWindow)
open Crypto.Poly1305.RISCV64
open Crypto.BlsFpSqrt.RISCV64 (setStatus reported report)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

private theorem return_data (s : CPU) : dataEvents finish s = dataEvents (callerLeave 0) (reported s 0) := by
  change dataEvents (callerLeave 0) ((setStatus 0).step s) = _
  rw [report]

theorem tail_span : byteLength (riscvInstructions.take 21) = 50 := by decide +kernel

private theorem read_stack_after {base : Addr} {c : Invocation base} {s : CPU}
    (atTail : Powered c s) (p : Addr) (inside : (savedArea c.cpu).Contains p) :
    s.mem.canRead p 1 = true := by
  have old := c.stackRead p (saved_inside c p inside)
  have prelude : (powerEntry c.cpu).mem.canRead p 1 = true := by
    rw [power_memory, (prepare c.cpu).memory]
    exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ old
  have one : s.mem.cells p = (powerEntry c.cpu).mem.cells p := atTail.saved p inside
  simpa [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, one] using prelude

private theorem tail_grant {base : Addr} {c : Invocation base} {s : CPU} (atTail : Powered c s)
    (a : Access) (present : a ∈ dataEvents finish s) :
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  rw [return_data, caller_return_events] at present
  obtain ⟨slot, member, rfl⟩ := List.mem_map.mp present
  have fit := slot_index slot member
  have even : ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * slot.index)).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have root := saved_aligned c
    omega
  simp only [slot_address atTail, Access.permitted, Access.span, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨even, ?_⟩, ?_⟩
  · exact caller_region_read _ _ (saved_valid c) (read_stack_after atTail)
      _ _ (by change 8 * slot.index + 8 ≤ 104; omega)
  · change RAMWindow ((frame c.cpu).base + 1008#64 + BitVec.ofNat 64 (8 * slot.index)) 8
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 1008 = 1008#64 from rfl, ← BitVec.ofNat_add]
    exact c.stackRAM.offset (k := 1008 + 8 * slot.index) (size := 8) (by omega) (by decide)

theorem code_unchanged {base : Addr} (c : Invocation base) {s : CPU} (atTail : Powered c s) :
    loaded riscvInstructions base s := by
  intro i bound
  let p := base + BitVec.ofNat 64 i
  have inside : (inverseArea base).Contains p :=
    caller_region_contains_offset (inverseArea base) c.inversePlacement.window.noWrap i (by
      change i < byteLength riscvInstructions + 2
      omega)
  have same := atTail.frame p
    (fun h => c.separated p (.inr h) (.inl inside))
    (fun h => c.separated p (.inl h) (.inl inside))
  exact (congrArg UInt8.ofBitVec (read8_of_cell p same)).trans (c.inverseCode i bound)

theorem tail_access {base : Addr} {c : Invocation base} {s : CPU} (atTail : Powered c s) :
    SegmentAccess tailImage finish s (finished s) := by
  have image : loaded (riscvInstructions.take 21 ++ tailImage ++ []) base s := by
    rw [List.append_nil, tailImage, List.take_append_drop]
    exact code_unchanged c atTail
  have even : s.pc.toNat % 2 = 0 := by
    rw [atTail.pc, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod, c.codeAligned]
    decide
  have exec : s.mem.canExec base (byteLength riscvInstructions + 2) = true := by
    unfold Arm64.Memory.canExec
    rw [allPerm_eq_of_perm atTail.permission (·.x)]
    exact c.inversePlacement.executable
  exact segmentFromLoadedText base (riscvInstructions.take 21) tailImage [] finish
    (by rw [tail_span]; exact atTail.pc) even image _ c.inversePlacement.window exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun a h => (tail_grant atTail a h).1)
    (fun a h => (tail_grant atTail a h).2)

theorem tail_replay {base : Addr} {c : Invocation base} {s : CPU} (atTail : Powered c s) :
    ∃ events, Replay tailImage s.pc s finish events (finished s) := by
  let access := tail_access atTail
  exact fragment_replay finish_checked (by simp) access.imageBytes access.executable access.grants

end Crypto.BlsFpInverse.RISCV64.Standard
