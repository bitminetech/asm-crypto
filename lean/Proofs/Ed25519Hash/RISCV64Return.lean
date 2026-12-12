import Proofs.Ed25519Hash.RISCV64OuterFrame

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline (BorrowScope)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace observePolyCode)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlots frameSlot)
open Crypto.Poly1305.RISCV64 (execute callerLeave dataEvents savedOffset frameSlotAddress scalar Op
  caller_return_slot caller_return_stack caller_return_pc caller_return_memory aligned_add
  execute_keeps_register align_link)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)

def returned (s : CPU) : CPU := execute (callerLeave 304) s

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem return_data (s : CPU) :
    dataEvents (callerLeave 304) s = frameSlots.map (fun slot => .read (frameSlotAddress 304 s slot) .double) := by
  simp (config := {decide := true}) [callerLeave, dataEvents, frameSlots, scalar, frameSlotAddress, savedOffset,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, CPU.reg, CPU.put, CPU.advance]

structure ReturnedABI (s out : CPU) : Prop where
  pc : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  status : out.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

set_option maxRecDepth 8192 in
theorem return_replay {base : Addr} {s out : CPU} {scope : BorrowScope} {events}
    (text : WrapperText base s) (path : BorrowedSailTrace scope.protected s events out)
    (rights : ScopedPermissions scope s.mem) (pc : out.pc = base + 94#64)
    (stack : out.reg 2#5 = frameBase s) (status : out.reg 10#5 = 0#64)
    (ram : RAMWindow (fullFrame s).base 1280)
    (aligned : (s.reg 2#5).toNat % 16 = 0)
    (readable : ∀ p, (fullFrame s).Contains p → s.mem.canRead p 1 = true)
    (saved : OuterSaved s out) (even : (s.reg 1#5).toNat % 2 = 0) :
    BorrowedSailTrace scope.protected out (observePolyCode (callerLeave 304) out) (returned out) ∧
      ReturnedABI s (returned out) ∧ (returned out).mem = out.mem := by
  have savedAt : out.reg 2#5 + 304#64 = Crypto.Poly1305.RISCV64.savedBase s := by
    rw [stack]
    change s.reg 2#5 - 416#64 + 304#64 = s.reg 2#5 - 112#64
    bv_omega
  have shape (slot : Crypto.HMACSHA256.RISCV64.FrameSlot) :
      frameSlotAddress 304 out slot = (outerSaves s).base + BitVec.ofNat 64 (8 * slot.index) := by
    rw [frameSlotAddress, savedOffset, BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [outerSaves_base]
    exact congrArg (· + BitVec.ofNat 64 (8 * slot.index)) savedAt
  have admit (a : Access) (observed : a ∈ dataEvents (callerLeave 304) out) :
      a.permitted out.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [return_data] at observed
    obtain ⟨slot, member, rfl⟩ := List.mem_map.mp observed
    have bounds : frameSlots.all (fun slot => decide (slot.index < 13)) = true := by decide +kernel
    have i : slot.index < 13 := of_decide_eq_true (List.all_eq_true.mp bounds slot member)
    have place : RAMWindow (outerSaves s).base 104 := ram.offset (k := 1168) (by decide) (by decide)
    have atSlot : RAMWindow ((outerSaves s).base + BitVec.ofNat 64 (8 * slot.index)) 8 :=
      place.offset (by omega) (by decide)
    have read (p : Addr) (hit : (outerSaves s).Contains p) : out.mem.canRead p 1 = true :=
      path.keepsRead _ _ (readable _ (outerSaves_inside _ ram.noWrap _ hit))
    have granted := caller_region_read out.mem (outerSaves s) place.noWrap read (8 * slot.index) 8
      (by change 8 * slot.index + 8 ≤ 104; omega)
    have alignedSlot : (frameSlotAddress 304 out slot).toNat % 8 = 0 := by
      rw [frameSlotAddress, stack]
      apply aligned_add
      · have := frameAligned s aligned; omega
      · rw [savedOffset, BitVec.toNat_ofNat]
        omega
    exact ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr alignedSlot, (shape slot).symm ▸ granted⟩, (shape slot).symm ▸ atSlot⟩
  refine ⟨wrapperPhase .leave (text.keep path) pc (rights.preserved path.permissions)
    (fun a h => (admit a h).1) (fun a h => (admit a h).2), ⟨?_, ?_, ?_, ?_⟩, caller_return_memory 304 out⟩
  · unfold returned
    rw [caller_return_pc, show BitVec.ofNat 64 304 = 304#64 from rfl, savedAt]
    have ret : out.mem.read64 (Crypto.Poly1305.RISCV64.savedBase s) = s.reg 1#5 := by
      have savedWord := outer_saved_word ram.noWrap saved 0
      change out.mem.read64 (Crypto.Poly1305.RISCV64.savedBase s + 0#64) = s.reg 1#5 at savedWord
      simpa only [BitVec.add_zero] using savedWord
    rw [ret]
    exact align_link _ even
  · unfold returned
    rw [caller_return_stack, stack]
    change s.reg 2#5 - 416#64 + 416#64 = s.reg 2#5
    bv_omega
  · exact (execute_keeps_register (callerLeave 304) out 10#5 (by decide +kernel)).trans status
  · intro i
    have member : ∀ j : Fin 13, frameSlot j.val ∈ frameSlots := by decide +kernel
    unfold returned
    rw [caller_return_slot _ _ _ (member i), shape, outerSaves_base]
    have index : ∀ j : Fin 13, (frameSlot j.val).index = j.val := by decide +kernel
    rw [index i]
    exact outer_saved_word ram.noWrap saved i

end Crypto.Ed25519.Hash.RISCV64
