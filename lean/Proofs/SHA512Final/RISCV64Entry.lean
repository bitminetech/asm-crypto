import Proofs.SHA512Blocks.RISCV64OrdinaryFinalMark
import Reference.SHA512Final

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText BorrowedPhase)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512CallerRebindImage.RISCV64 (final)

structure Entry (base : Addr) (s : CPU) (input : Input) : Prop where
  pc : s.pc = base
  aligned : base.toNat % 2 = 0
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  stackWrite : s.mem.canWrite (reservedStack s 0) 112 = true
  stackRAM : RAMWindow (reservedStack s 0) 112
  text : Nonempty (CallerText final base (byteLength final + 2) s)
  count : s.mem.read64 (s.reg 10#5 + 64#64) = input.count

private theorem savePacked : ∀ c ∈ seedFinalizeFrameImage, ChunkPacked c := by
  unfold ChunkPacked
  decide +kernel

private theorem finalFramePrefix : seedFinalizeFrameImage ++ final.drop 14 = final := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
noncomputable def saveAccess {base s input} (entry : Entry base s input) :
    SegmentAccess seedFinalizeFrameImage (callerEnter 0) s (seedFinalizeEntered s) := by
  let loaded := Classical.choice entry.text
  have even : s.pc.toNat % 2 = 0 := entry.pc.symm ▸ entry.aligned
  have aligned : (reservedStack s 0).toNat % 8 = 0 := by
    rw [reservedStack, BitVec.toNat_sub]
    have old := entry.stackAligned
    change (2^64 - 112 + (s.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  have grants (event : Access) (used : event ∈ dataEvents (callerEnter 0) s) :
      event.permitted s.mem = true ∧ RAMWindow event.span.1 event.span.2 := by
    rw [caller_enter_data] at used
    obtain ⟨slot, present, rfl⟩ := List.mem_map.mp used
    have ix : slot.index < 13 := of_decide_eq_true
      (List.all_eq_true.mp (show frameSlots.all (fun k => decide (k.index < 13)) = true by decide +kernel) slot present)
    have off : (savedOffset 0 slot).toNat % 8 = 0 := by rw [savedOffset, BitVec.toNat_ofNat]; omega
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    have space : 8 * slot.index + 8 ≤ 112 := by omega
    have access : RAMWindow (reservedStack s 0 + BitVec.ofNat 64 (8 * slot.index)) 8 :=
      entry.stackRAM.offset space (by decide)
    refine ⟨⟨aligned_add _ _ aligned off, ?_⟩, ?_⟩
    swap
    simpa only [Access.span, Width.bytes, savedOffset, Nat.zero_add] using access
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j hj
    rw [savedOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp entry.stackWrite _ (by omega)
  have fetched : byteLength [] + byteLength seedFinalizeFrameImage + 2 ≤ byteLength final + 2 := by decide +kernel
  exact segmentFromLoadedText base [] seedFinalizeFrameImage (final.drop 14) (callerEnter 0)
    (by simpa [byteLength] using entry.pc) even (by simpa only [List.nil_append, finalFramePrefix] using loaded.loaded)
    (byteLength final + 2) loaded.ram loaded.exec fetched savePacked
    (fun e h => (grants e h).1) (fun e h => (grants e h).2)

theorem save_replays {base s input} (entry : Entry base s input) (scope : Crypto.Baseline.BorrowScope)
    (permissions : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (seedFinalizeEntered s) :=
  BorrowedPhase.fromSeed
    (ScopedSeedPhase.segment (saveAccess entry) seedFinalize_frame_checked.1
      seedFinalize_frame_checked.2 seedFinalizeFrame_decode) permissions

theorem markGeometry (s : CPU) :
    (seedFinalizeEntered s).pc = s.pc + 28#64 ∧
      (seedFinalizeEntered s).reg 10#5 = s.reg 10#5 ∧
      (seedFinalizeEntered s).reg 11#5 = s.reg 11#5 ∧
      (seedFinalizeEntered s).reg 2#5 = s.reg 2#5 - 112#64 := by
  let marked := seedFinalizeEntered s
  have enter := caller_enter_execution s 0
  have registers (r : BitVec 5) : marked.reg r = (s.put 2#5 (reservedStack s 0)).reg r := by
    unfold CPU.reg
    change (if r = 0 then 0 else (execute (callerEnter 0) s).regs[r.toNat]) = _
    rw [enter.1]
  refine ⟨enter.2.1, (registers 10#5).trans (by simp [Crypto.RISCV64.reg_put]),
    (registers 11#5).trans (by simp [Crypto.RISCV64.reg_put]), ?_⟩
  rw [registers, Crypto.RISCV64.reg_put, if_pos rfl, reservedStack]
  rfl

end Crypto.SHA512Final.RISCV64
