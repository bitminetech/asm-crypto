import Proofs.Ed25519PublicKey.RISCV64CallerSHAFinalize
import Proofs.SHA512Block.RISCV64SeedWrapperSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.entry

structure SHAWrapperReturnMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base 88 s
  pc : s.pc = base + 54#64
  even : s.pc.toNat % 2 = 0
  stack : RAMWindow (s.reg 2#5 + 208#64) 104
  aligned : (s.reg 2#5 + 208#64).toNat % 8 = 0
  read : ∀ j < 104, s.mem.canRead (s.reg 2#5 + 208#64 + BitVec.ofNat 64 j) 1 = true

structure SHAWrapperReturnAccess (s : CPU) where
  status : Part seedWrapperStatusImage seedFinalizeStatus s
  leave : Part seedWrapperReturn (callerLeave 208) (execute seedFinalizeStatus s)

set_option maxRecDepth 8192 in
theorem seedSHAWrapperReturn_fromMemory {base : Addr} {s : CPU} (entry : SHAWrapperReturnMemory base s) :
    SHAWrapperReturnAccess s := by
  let exit := execute seedFinalizeStatus s
  have split : image.take 24 ++ seedWrapperStatusImage ++ image.drop 25 = image := by decide +kernel
  have status : Part seedWrapperStatusImage seedFinalizeStatus s :=
    segmentFromLoadedText base (image.take 24) seedWrapperStatusImage (image.drop 25) seedFinalizeStatus
      entry.pc entry.even (by rw [split]; exact entry.text.loaded) 88 entry.text.ram entry.text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have text := entry.text.segment status (by decide +kernel) rfl
  have effect := seedFinalizeStatus_effect s
  have exitPC : exit.pc = base + 56#64 := by
    rw [show exit.pc = _ from effect.2.2.2, entry.pc, BitVec.add_assoc]
    rfl
  have even : exit.pc.toNat % 2 = 0 := by
    rw [show exit.pc = _ from effect.2.2.2]
    exact forwardEven s.pc 2 entry.even (by decide)
  have separate : image.take 25 ++ seedWrapperReturn = image := List.take_append_drop 25 _
  have grants (a : Access) (h : a ∈ dataEvents (callerLeave 208) exit) :
      a.permitted exit.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [caller_return_events] at h
    obtain ⟨slot, member, rfl⟩ := List.mem_map.mp h
    have checked : List.all frameSlots (fun slot : FrameSlot => decide (slot.index < 13)) = true := by decide +kernel
    have fit := of_decide_eq_true (List.all_eq_true.mp checked slot member)
    have pos : frameSlotAddress 208 exit slot = (s.reg 2#5 + 208#64) + wordOffset slot.index := by
      unfold frameSlotAddress savedOffset wordOffset
      rw [show exit.reg 2#5 = _ from effect.2.1, BitVec.ofNat_add, BitVec.add_assoc]
    simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq, pos]
    have aligned : (wordOffset slot.index).toNat % 8 = 0 := by
      rw [wordOffset, BitVec.toNat_ofNat]
      omega
    refine ⟨⟨aligned_add _ _ entry.aligned aligned, ?_⟩,
      entry.stack.offset (k := 8 * slot.index) (size := 8) (by omega) (by decide)⟩
    apply shaReadFromBytes
    intro j bound
    rw [show exit.mem = _ from effect.2.2.1, wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.read _ (by omega)
  have leave : Part seedWrapperReturn (callerLeave 208) exit :=
    segmentFromLoadedText base (image.take 25) seedWrapperReturn [] (callerLeave 208)
      exitPC even (by rw [List.append_nil, separate]; exact text.loaded) 88 text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (fun a h => (grants a h).1) (fun a h => (grants a h).2)
  exact ⟨status, leave⟩

end Crypto.Ed25519.PublicKey.RISCV64
