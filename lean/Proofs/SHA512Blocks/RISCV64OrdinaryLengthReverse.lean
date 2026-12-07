import Proofs.SHA512Blocks.RISCV64OrdinaryLengthReverseAdmission

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace forwardEven segmentFromLoadedText
  borrowedSegment_observed)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Keccak256 (logical_read_one logical_write_one)

open Crypto.Keccak256 (byteLength)
open Crypto.SHA512OneShot.RISCV64 (LengthPlacement writeEncodedLength writeLength_sailTracePublic)
private abbrev image := Crypto.SHA512CallerRebindImage.RISCV64.final
private abbrev imageBytes := byteLength image + 2

abbrev Invocation.reverseEntry {base : Addr} (call : Invocation base) := Crypto.SHA512OneShot.RISCV64.reverseStart (lengthEntry call)

private structure StoredTrace {base : Addr} (call : Invocation base) where
  events : List (List Crypto.RISCV64.Access)
  path : BorrowedSailTrace call.memory.scope.protected call.view events call.lengthStored

private theorem storedPC {base : Addr} (call : Invocation base) :
    call.lengthStored.pc = base + 464#64 + 168#64 := by
  have ready := ordinaryLengthStoreMemory call
  have words := Crypto.SHA512OneShot.RISCV64.runLengthStores_effect call.lengthStoreStart ready.index 8 (by decide)
  rw [show call.lengthStored.pc = _ from words.pc, ready.pc]
  simp only [BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
noncomputable def ordinaryReverseSetup {base : Addr} (call : Invocation base) :
    SegmentAccess lengthReverseSetupImage lengthReverseSetup call.lengthStored call.reverseEntry := by
  have cert : Nonempty (StoredTrace call) := by
    obtain ⟨es, trace⟩ := ordinaryLengthStored_borrowed call
    exact ⟨⟨es, trace⟩⟩
  let path := (Classical.choice cert).path
  have code := (call.codeSlice image 464 imageBytes (by decide +kernel) (by decide +kernel) (by unfold imageBytes; omega) call.caller.code.finalCode).native path
  have pc := storedPC call
  have even : call.lengthStored.pc.toNat % 2 = 0 := by
    rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 168 (forwardEven _ 464 (by omega) (by decide)) (by decide)
  have split : image.take 57 ++ lengthReverseSetupImage ++ image.drop 59 = image := by decide +kernel
  exact segmentFromLoadedText (base + 464#64) (image.take 57) lengthReverseSetupImage (image.drop 59)
    lengthReverseSetup pc even (by rw [split]; exact code.loaded) imageBytes code.ram code.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

theorem ordinaryReverseSetup_borrowed {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.reverseEntry := by
  obtain ⟨_, prior⟩ := ordinaryLengthStored_borrowed call
  have done := borrowedSegment_observed (ordinaryReverseSetup call) (by decide +kernel) (by decide +kernel)
    lengthReverseSetup_decode (call.scoped.preserved prior.permissions)
  exact ⟨_, prior.append done⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem ordinaryReverseMemory {base : Addr} (call : Invocation base) :
    OrdinaryLengthReverseMemory (base + 464#64) call.reverseEntry := by
  let u := call.lengthStored
  let t := call.reverseEntry
  have k := ordinaryLengthStoreArgs call
  have words := Crypto.SHA512OneShot.RISCV64.runLengthStores_effect call.lengthStoreStart k.index 8 (by decide)
  have controls := reverseSetup_view u
  have pc : t.pc = base + 464#64 + 174#64 := by
    rw [show t.pc = _ from controls.2.2.2.1, storedPC call, BitVec.add_assoc]
    rfl
  have writeBase : t.reg 28#5 = call.memory.frame.base + 1048#64 := by
    rw [show t.reg 28#5 = _ from controls.2.1, show u.reg 18#5 = _ from words.buffer,
      k.buffer, (ordinaryLengthGeometry call).buffer]
    change call.view.reg 2#5 - 320#64 + 72#64 + 112#64 = call.view.reg 2#5 - 1184#64 + 1048#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  obtain ⟨_, path⟩ := ordinaryReverseSetup_borrowed call
  have frameRAM := call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))
  have text := (call.codeSlice image 464 imageBytes (by decide +kernel) (by decide +kernel) (by unfold imageBytes; omega) call.caller.code.finalCode).native path
  refine ⟨text, pc, ?_, controls.1, ?_, ?_, ?_⟩
  · rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 174 (forwardEven _ 464 (by omega) (by decide)) (by decide)
  · rw [writeBase]
    exact frameRAM.offset (k := 1048) (size := 16) (by change 1048 + 16 ≤ 1184; decide) (by decide)
  · intro j fit
    rw [writeBase, BitVec.add_assoc, ← show BitVec.ofNat 64 1048 = 1048#64 from rfl, ← BitVec.ofNat_add]
    exact path.keepsRead _ 1 (logical_read_one call.caller.memory (.inr (.inr (.inl (caller_region_contains_offset _
      call.caller.memory.frameValid _ (by change 1048 + j < 1184; omega))))))
  · intro j fit
    change t.mem.allPerm (fun p => p.w && !p.x) _ 1 = true
    rw [allPerm_eq_of_perm path.permissions, writeBase, BitVec.add_assoc, ← show BitVec.ofNat 64 1048 = 1048#64 from rfl,
      ← BitVec.ofNat_add]
    exact logical_write_one call.caller.memory (.inr (caller_region_contains_offset _
      call.caller.memory.frameValid _ (by change 1048 + j < 1184; omega)))

noncomputable def ordinaryLengthPlacement {base : Addr} (call : Invocation base) : LengthPlacement (lengthEntry call) :=
  ⟨ordinaryLengthSetupPlacement call, ordinaryLengthStorePlacement call, ordinaryReverseSetup call,
    ordinaryLengthReverse_fromMemory (ordinaryReverseMemory call)⟩

theorem ordinaryLengthWritten_borrowed {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es (writeEncodedLength (lengthEntry call)) := by
  obtain ⟨_, before⟩ := ordinaryLengthEntry_borrowed call
  have grants := call.scoped.preserved before.permissions
  let native := ordinaryLengthPlacement call
  obtain ⟨_, wrote, _, _, _⟩ := writeLength_sailTracePublic native native grants grants ⟨rfl, fun _ _ => rfl⟩
    _ _ rfl rfl
  exact ⟨_, before.append wrote⟩

end Crypto.SHA512Blocks.RISCV64.Caller
