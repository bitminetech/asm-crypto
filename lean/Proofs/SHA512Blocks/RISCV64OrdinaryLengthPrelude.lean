import Proofs.SHA512Blocks.RISCV64OrdinaryExtraClear
import Proofs.SHA512OneShot.RISCV64LengthStageSail

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.Poly1305.RISCV64 (dataEvents aligned_add)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_observed segmentFromLoadedText forwardEven
  shaReadFromBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (logical_read_one byteLength)

private abbrev image := Crypto.SHA512CallerRebindImage.RISCV64.final
private abbrev imageBytes := byteLength image + 2

private structure LengthEntryTrace {base : Addr} (call : Invocation base) where
  events : List (List Access)
  path : BorrowedSailTrace call.memory.scope.protected call.view events (lengthEntry call)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
noncomputable def ordinaryLengthSetupPlacement {base : Addr} (call : Invocation base) :
    SegmentAccess lengthSetupImage lengthSetupCore (lengthEntry call) (Crypto.SHA512OneShot.RISCV64.lengthStart (lengthEntry call)) := by
  have ready : Nonempty (LengthEntryTrace call) := by
    obtain ⟨es, trace⟩ := ordinaryLengthEntry_borrowed call
    exact ⟨⟨es, trace⟩⟩
  let path := (Classical.choice ready).path
  have f := ordinaryLengthGeometry call
  have code := (call.codeSlice image 464 imageBytes (by decide +kernel) (by decide +kernel) (by unfold imageBytes; omega) call.caller.code.finalCode).native path
  have even : (lengthEntry call).pc.toNat % 2 = 0 := by
    rw [f.pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 128 (forwardEven _ 464 (by omega) (by decide)) (by decide)
  have payload : (lengthEntry call).reg 8#5 + 64#64 = call.memory.frame.base + 928#64 := by
    rw [f.context]
    change call.view.reg 2#5 - 320#64 + 64#64 = call.view.reg 2#5 - 1184#64 + 928#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have frameRAM := call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))
  have aligned : call.memory.frame.base.toNat % 8 = 0 := by
    have h : (call.view.reg 2#5).toNat % 16 = 0 := call.caller.stackAligned
    change (call.view.reg 2#5 - 1184#64).toNat % 8 = 0
    rw [BitVec.toNat_sub]
    change (2^64 - 1184 + (call.view.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  have read (a : Access) (used : a ∈ dataEvents lengthSetupCore (lengthEntry call)) :
      a.permitted (lengthEntry call).mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    have access (s : CPU) : dataEvents lengthSetupCore s = [.read (s.reg 8#5 + 64#64) .double] := rfl
    rw [access, List.mem_singleton] at used
    subst a
    rw [show (Access.read ((lengthEntry call).reg 8#5 + 64#64) .double) = .read (call.memory.frame.base + 928#64) .double from
      congrArg (fun p => Access.read p .double) payload]
    simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨aligned_add _ _ aligned (by decide), ?_⟩,
      frameRAM.offset (k := 928) (size := 8) (by change 928 + 8 ≤ 1184; decide) (by decide)⟩
    apply path.keepsRead _ 8
    apply shaReadFromBytes
    intro j hj
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 928 = 928#64 from rfl, ← BitVec.ofNat_add]
    exact logical_read_one call.caller.memory (.inr (.inr (.inl (caller_region_contains_offset _
      call.caller.memory.frameValid _ (by change 928 + j < 1184; omega)))))
  have split : image.take 45 ++ lengthSetupImage ++ image.drop 50 = image := by decide +kernel
  exact segmentFromLoadedText (base + 464#64) (image.take 45) lengthSetupImage (image.drop 50)
    lengthSetupCore f.pc even (by rw [split]; exact code.loaded) imageBytes code.ram code.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (fun a h => (read a h).1) (fun a h => (read a h).2)

theorem ordinaryLengthSetup_borrowed {base : Addr} (call : Invocation base) :
    Crypto.Ed25519.PublicKey.RISCV64.BorrowedPhase call.memory.scope.protected call.view
      (Crypto.SHA512OneShot.RISCV64.lengthStart (lengthEntry call)) := by
  obtain ⟨_, prior⟩ := ordinaryLengthEntry_borrowed call
  have done := borrowedSegment_observed (ordinaryLengthSetupPlacement call) (by decide +kernel) (by decide +kernel)
    lengthSetup_decode (call.scoped.preserved prior.permissions)
  exact ⟨_, prior.append done⟩

end Crypto.SHA512Blocks.RISCV64.Caller
