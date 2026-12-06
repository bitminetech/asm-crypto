import Proofs.Ed25519PublicKey.RISCV64PublicKeyCallArgs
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

def expandReadyReturn (s : CPU) := runPrune (expandAfterHash s)

private theorem multiply_keeps_dst (s : CPU) :
    (execute publicKeyMultiplyCall s).reg 8#5 = s.reg 8#5 := by
  simp (config := {decide := true}) [execute, publicKeyMultiplyCall, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put, CPU.reg]

attribute [local irreducible] execute runPrune mulLoop pointMulEntry

set_option maxRecDepth 8192 in
theorem expandReturned_abi (s : CPU) (stack : (expandAfterHash s).reg 2#5 = reservedStack s 64)
    (frame : SavedCallerReturn s (expandReadyReturn s)) :
    PointCoreABI s (expandReturned s) := by
  have pruned := runPrune_effect (expandAfterHash s)
  exact callReturn_abi s (expandReadyReturn s) 64 (pruned.stack.trans stack) frame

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

set_option maxRecDepth 8192 in
theorem publicKeyEncode_destination (s : CPU)
    (expanded : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s))
    (multiplied : PointCoreABI (publicKeyMultiplyEntry s) (publicKeyMultiplied s)) :
    (publicKeyEncodeEntry s).reg 10#5 = s.reg 11#5 := by
  have encoded := publicKeyEncode_callArgs s
  have multiplyArg := multiply_keeps_dst (publicKeyExpanded s)
  exact encoded.1.trans ((multiplied.regs ⟨1, by decide⟩).trans
    (multiplyArg.trans ((expanded.regs ⟨1, by decide⟩).trans (publicKeyExpand_callArgs s).1)))

end Crypto.Ed25519.PublicKey.RISCV64
