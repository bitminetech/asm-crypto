import Proofs.SHA512Blocks.RISCV64OrdinaryFinalEntry

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText BorrowedPhase)
open Crypto.SHA512CallerRebindImage.RISCV64 (final)

private theorem savePacked : ∀ c ∈ seedFinalizeFrameImage, ChunkPacked c := by unfold ChunkPacked; decide +kernel
private theorem finalFramePrefix : seedFinalizeFrameImage ++ final.drop 14 = final := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
noncomputable def ordinaryFinalSave {base : Addr} (c : Invocation base) :
    SegmentAccess seedFinalizeFrameImage (callerEnter 0) (arbitraryFinalEntry c.view c.message.bytes.size) (seedFinalizeEntered (arbitraryFinalEntry c.view c.message.bytes.size)) := by
  let s := arbitraryFinalEntry c.view c.message.bytes.size
  let frame := regionSlice c.memory.frame 752 112
  have fit : 752 + 112 ≤ c.memory.frame.bytes := by change 752 + 112 ≤ 1184; decide
  have frameValid := regionSlice_valid c.memory.frame 752 112 c.caller.memory.frameValid fit
  have inFrame (p : Addr) (h : frame.Contains p) : c.memory.frame.Contains p :=
    regionSlice_inside c.memory.frame 752 112 c.caller.memory.frameValid fit p h
  let phase := ordinaryFinalEntry c
  have addr : s.pc = base + 464#64 := phase.pc
  have front := c.codeSlice final 464 (byteLength final + 2) (by decide +kernel) (by decide +kernel)
    (by omega) c.caller.code.finalCode
  have text : Nonempty (CallerText final (base + 464#64) (byteLength final + 2) s) := by
    obtain ⟨_, path⟩ := ordinaryFinalEntry_borrowed c
    exact ⟨front.native path⟩
  let loaded := Classical.choice text
  have even : s.pc.toNat % 2 = 0 := by
    rw [addr, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod]
    have := c.caller.imageAligned
    change (base.toNat % 2 + 0) % 2 = 0
    omega
  have region : reservedStack s 0 = frame.base := by
    rw [reservedStack, phase.stack, BitVec.sub_sub]
    change c.view.reg 2#5 - 432#64 = c.view.reg 2#5 - 1184#64 + 752#64
    rw [show (1184#64 : Addr) = 432#64 + 752#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have aligned : frame.base.toNat % 8 = 0 := by
    rw [← region, reservedStack, phase.stack, BitVec.sub_sub, BitVec.toNat_sub]
    have := c.caller.stackAligned
    have reg : c.view.reg 2#5 = c.cpu.reg 2#5 := rfl
    rw [reg]
    change (2^64 - 432 + (c.cpu.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  obtain ⟨_, native⟩ := ordinaryFinalEntry_borrowed c
  have before := c.spanWrite frame frameValid (fun p h => .inr (inFrame p h))
  have writable : s.mem.canWrite frame.base 112 = true := by
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i fit
    rw [show s.mem.perm (frame.base + BitVec.ofNat 64 i) = _ from native.permissions _]
    exact (allPerm_true_iff _ _ _ _).mp before i fit
  have ram := c.spanRAM frame frameValid (by decide : 0 < 112) (fun p h => .inr (.inr (inFrame p h)))
  have grants (event : Access) (used : event ∈ dataEvents (callerEnter 0) s) :
      event.permitted s.mem = true ∧ RAMWindow event.span.1 event.span.2 := by
    rw [caller_enter_data] at used
    obtain ⟨slot, present, rfl⟩ := List.mem_map.mp used
    have ix : slot.index < 13 := of_decide_eq_true
      (List.all_eq_true.mp (show frameSlots.all (fun k => decide (k.index < 13)) = true by decide +kernel) slot present)
    have off : (savedOffset 0 slot).toNat % 8 = 0 := by rw [savedOffset, BitVec.toNat_ofNat]; omega
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    rw [region]
    have space : 8 * slot.index + 8 ≤ 112 := by omega
    have access : RAMWindow (frame.base + BitVec.ofNat 64 (8 * slot.index)) 8 :=
      ram.offset space (by decide)
    refine ⟨⟨aligned_add _ _ aligned off, ?_⟩, ?_⟩
    swap
    simpa only [Access.span, Width.bytes, savedOffset, Nat.zero_add] using access
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j hj
    rw [savedOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp writable _ (by omega)
  have fetched : byteLength [] + byteLength seedFinalizeFrameImage + 2 ≤ byteLength final + 2 := by decide +kernel
  exact segmentFromLoadedText (base + 464#64) [] seedFinalizeFrameImage (final.drop 14) (callerEnter 0)
    (by simpa [byteLength] using addr) even (by simpa only [List.nil_append, finalFramePrefix] using loaded.loaded)
    (byteLength final + 2) loaded.ram loaded.exec fetched savePacked
    (fun e h => (grants e h).1) (fun e h => (grants e h).2)

end Crypto.SHA512Blocks.RISCV64.Caller
