import Proofs.Ed25519PublicKey.RISCV64ReboundEncodeDispatch
import Proofs.Ed25519PublicKey.RISCV64CallerPowerEntry
import Proofs.Ed25519PublicKey.SailEd25519PublicKeyReturnDecode

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_advance reg_put reg_zero)
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions FrameSlot frameSlots)

set_option maxRecDepth 8192 in
theorem callerPublicKeyReturn_fromMemory {s : CPU} {base : Addr}
    (text : CallerText publicKeyInstructions base 96 s) (pc : s.pc = base + 62#64) (even : base.toNat % 2 = 0)
    (frame : PointByteArea s (s.reg 2#5 + 192#64) 104) :
    SegmentAccess publicKeyReturnImage publicKeyReturnCode s (execute publicKeyReturnCode s) := by
  have split : publicKeyInstructions.take 26 ++ publicKeyReturnImage = publicKeyInstructions := List.take_append_drop _ _
  let zero := (Crypto.Poly1305.RISCV64.scalar (.addi 10 0 0#64) 2).step s
  have sp : zero.reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [zero, Crypto.Poly1305.RISCV64.scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  have data : dataEvents publicKeyReturnCode s = dataEvents (callerLeave 192) zero := rfl
  have grant (a : Access) (h : a ∈ dataEvents publicKeyReturnCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [data, callerLeaveData, sp] at h
    obtain ⟨slot, found, eq⟩ := List.mem_map.mp h
    have fit := of_decide_eq_true (List.all_eq_true.mp
      (show frameSlots.all (fun r => decide (r.index < 13)) = true by decide +kernel) slot found)
    subst a
    change (Access.read (s.reg 2#5 + savedOffset 192 slot) .double).permitted s.mem = true ∧
      RAMWindow (s.reg 2#5 + savedOffset 192 slot) 8
    rw [savedOffset, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact frame.readWord (8 * slot.index) (by omega) (by omega)
  exact segmentFromLoadedText base (publicKeyInstructions.take 26) publicKeyReturnImage []
    publicKeyReturnCode pc (by rw [pc]; exact forwardEven base 62 even (by decide))
    (by rw [List.append_nil, split]; exact text.loaded) 96 text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grant a h).1) (fun a h => (grant a h).2)

private theorem execute_cons (head : Op) (tail : List Op) (s : CPU) :
    execute (head :: tail) s = execute tail (head.step s) := rfl

private theorem execute_nil (s : CPU) : execute [] s = s := rfl

private def statusZeroOp : Op := scalar (.addi 10 0 0#64) 2

private theorem return_seq (s : CPU) :
    execute publicKeyReturnCode s = execute (callerLeave 192) (statusZeroOp.step s) :=
  execute_cons statusZeroOp (callerLeave 192) s

private theorem status_mem (s : CPU) : (statusZeroOp.step s).mem = s.mem := rfl

private theorem status_zero (s : CPU) : (statusZeroOp.step s).reg 10#5 = 0#64 := by
  change (s.put 10#5 (s.reg 0#5 + 0#64) |>.advance 2).reg 10#5 = _
  rw [reg_advance, reg_put, if_neg (by decide : (10#5 : Reg) ≠ 0), if_pos rfl, BitVec.add_zero]
  exact reg_zero s

private theorem status_stack (s : CPU) : (statusZeroOp.step s).reg 2#5 = s.reg 2#5 := by
  change (s.put 10#5 (s.reg 0#5 + 0#64) |>.advance 2).reg 2#5 = _
  rw [reg_advance, reg_put, if_neg (by decide : (2#5 : Reg) ≠ 0), if_neg (by decide : (2#5 : Reg) ≠ 10#5)]

private def retPrefix := publicKeyReturnCode.dropLast

private theorem returnPublic {s t : CPU} (same : PublicFlow [0, 2] s t) :
    observePolyCode publicKeyReturnCode s = observePolyCode publicKeyReturnCode t := by
  have split : publicKeyReturnCode = retPrefix ++ [scalar .ret 2] := by decide +kernel
  rw [split]
  exact scalarReturn_observedPublic same (by decide +kernel)


private theorem reboundReturnDecode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < publicKeyReturnImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk publicKeyReturnImage m n := by
  apply ed25519publickeyreturnDecodeAtStarts m profile
  rw [← Option.some.inj ed25519publickeyreturnDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem reboundRootReturn_abi (root encoded : CPU)
    (stack : encoded.reg 2#5 = reservedStack root 192)
    (kept : SavedCallerReturn root encoded) :
    PointCoreABI root (execute publicKeyReturnCode encoded) ∧
      (execute publicKeyReturnCode encoded).reg 10#5 = 0#64 ∧
      (execute publicKeyReturnCode encoded).mem = encoded.mem := by
  let before := statusZeroOp.step encoded
  have frame : SavedCallerReturn root before := by
    have memory := status_mem encoded
    refine ⟨kept.aligned, ?_⟩
    intro i
    exact (congrArg (fun m : Arm64.Memory => m.read64 (savedBase root + BitVec.ofNat 64 (8 * i.val)))
      memory).trans (kept.slots i)
  rw [return_seq]
  exact ⟨callReturn_abi root before 192 ((status_stack encoded).trans stack) frame,
    (execute_keeps_register (callerLeave 192) before 10#5 (by decide +kernel)).trans (status_zero encoded),
    (caller_return_memory 192 before).trans (status_mem encoded)⟩

theorem reboundRootReturn_matched {s t : CPU} {a b : BorrowScope}
    (ps : SegmentAccess publicKeyReturnImage publicKeyReturnCode s (execute publicKeyReturnCode s))
    (pt : SegmentAccess publicKeyReturnImage publicKeyReturnCode t (execute publicKeyReturnCode t))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (execute publicKeyReturnCode s) ∧
      BorrowedSailTrace b.protected t es (execute publicKeyReturnCode t) ∧ es.length ≤ 128 := by
  have observed := returnPublic same
  have first := borrowedSegment_observed ps (by decide +kernel) (by decide +kernel) reboundReturnDecode rs
  have second := borrowedSegment_observed pt (by decide +kernel) (by decide +kernel) reboundReturnDecode rt
  refine ⟨_, first, observed.symm ▸ second, ?_⟩
  rw [observePolyCode_length]
  decide +kernel

end Crypto.Ed25519.PublicKey.RISCV64
