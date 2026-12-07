import Proofs.Ed25519PublicKey.RISCV64PointMulSail
import Proofs.Ed25519PublicKey.RISCV64PointMulOutside
import Proofs.Ed25519PublicKey.RISCV64PointMulEntryView

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index)

structure SavedCallerReturn (s ready : CPU) : Prop where
  aligned : (s.reg 1#5).toNat % 2 = 0
  slots : ∀ i : Fin 13, ready.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
    s.reg (frameSlot i.val).register

private theorem reserved_plus_local (s : CPU) (locals : Nat) :
    reservedStack s locals + BitVec.ofNat 64 locals = savedBase s := by
  unfold reservedStack savedBase
  rw [Nat.add_comm, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem callReturn_abi (s ready : CPU) (locals : Nat) (stack : ready.reg 2#5 = reservedStack s locals)
    (frame : SavedCallerReturn s ready) : PointCoreABI s (execute (callerLeave locals) ready) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [caller_return_stack, stack, reservedStack, BitVec.sub_add_cancel]
  · have link : ready.mem.read64 (savedBase s) = s.reg 1#5 := by simpa using frame.slots ⟨0, by decide⟩
    rw [caller_return_pc, stack, reserved_plus_local, link]
    exact align_link _ frame.aligned
  · intro i
    have all : frameSlots = (List.range 13).map frameSlot := by decide +kernel
    have member : frameSlot i.val ∈ frameSlots := by
      rw [all]
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    rw [caller_return_slot locals ready _ member, frameSlotAddress, savedOffset, frameSlot_index i,
      BitVec.ofNat_add, ← BitVec.add_assoc, stack, reserved_plus_local]
    exact frame.slots i

attribute [local irreducible] execute mulLoop pointMulEntry

set_option maxRecDepth 8192 in
theorem pointMulReturned_abi (s : CPU) (snapshot : SnapshotDisjoint (mulEntryPointers s) 12#5 256)
    (rounds : ∀ i < 256, PointMulIterationGeometry (mulLoop (pointMulEntry s) i))
    (output : PointOutputDisjoint (mulComputed s)) (frame : SavedCallerReturn s (mulCopied s)) :
    PointCoreABI s (mulReturned s) := by
  have start := pointMulEntry_initial s snapshot
  have loop := mulLoop_stack (pointMulEntry s) 256 rounds
  have data := pointOutput_effect (mulComputed s) output 16 (by decide)
  have stack : (mulCopied s).reg 2#5 = reservedStack s 384 :=
    (data.reg 2#5 (by decide)).trans (loop.trans start.stack)
  exact callReturn_abi s (mulCopied s) 384 stack frame

end Crypto.Ed25519.PublicKey.RISCV64
