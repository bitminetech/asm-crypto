import Proofs.Ed25519PublicKey.RISCV64CallerSHADigestOutput

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.final

structure SHAFinalReturnMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base 310 s
  pc : s.pc = base + 278#64
  even : s.pc.toNat % 2 = 0
  aligned : (s.reg 2#5).toNat % 8 = 0
  ram : RAMWindow (s.reg 2#5) 104
  read : ∀ j < 104, s.mem.canRead (s.reg 2#5 + BitVec.ofNat 64 j) 1 = true

set_option maxRecDepth 8192 in
theorem seedSHAFinalReturn_fromMemory {base : Addr} {s : CPU} (entry : SHAFinalReturnMemory base s) :
    Part seedFinalizeReturnImage (callerLeave 0) s := by
  have split : image.take 91 ++ seedFinalizeReturnImage = image := List.take_append_drop 91 _
  have grants (a : Access) (h : a ∈ dataEvents (callerLeave 0) s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [caller_return_events] at h
    obtain ⟨slot, member, rfl⟩ := List.mem_map.mp h
    have checked : List.all frameSlots (fun slot : FrameSlot => decide (slot.index < 13)) = true := by decide +kernel
    have fit := of_decide_eq_true (List.all_eq_true.mp checked slot member)
    have pos : frameSlotAddress 0 s slot = s.reg 2#5 + wordOffset slot.index := by
      simp [frameSlotAddress, savedOffset, wordOffset]
    simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq, pos]
    have even : (wordOffset slot.index).toNat % 8 = 0 := by
      rw [wordOffset, BitVec.toNat_ofNat]
      omega
    refine ⟨⟨aligned_add _ _ entry.aligned even, ?_⟩,
      entry.ram.offset (k := 8 * slot.index) (size := 8) (by omega) (by decide)⟩
    apply shaReadFromBytes
    intro j bound
    rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.read _ (by omega)
  exact segmentFromLoadedText base (image.take 91) seedFinalizeReturnImage [] (callerLeave 0) entry.pc entry.even
    (by rw [List.append_nil, split]; exact entry.text.loaded) 310 entry.text.ram entry.text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grants a h).1) (fun a h => (grants a h).2)

end Crypto.Ed25519.PublicKey.RISCV64
