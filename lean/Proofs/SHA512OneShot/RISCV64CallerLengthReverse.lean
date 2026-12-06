import Proofs.SHA512OneShot.RISCV64CallerLengthStores
import Proofs.Ed25519PublicKey.RISCV64SHALengthReverseAdmission

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace forwardEven segmentFromLoadedText
  borrowedSegment_observed SHALengthReverseMemory seedLengthReverse_fromMemory)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Keccak256 (logical_read_one logical_write_one)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.final

abbrev Invocation.reverseEntry {base : Addr} (call : Invocation base) := reverseStart call.lengthEntry

private structure StoredTrace {base : Addr} (call : Invocation base) where
  events : List (List Crypto.RISCV64.Access)
  path : BorrowedSailTrace call.memory.scope.protected call.view events call.lengthStored

private theorem storedPC {base : Addr} (call : Invocation base) :
    call.lengthStored.pc = base + 384#64 + 164#64 := by
  have ready := callerLengthStoreMemory call
  have words := Crypto.SHA512OneShot.RISCV64.runLengthStores_effect call.lengthStoreStart ready.index 8 (by decide)
  rw [show call.lengthStored.pc = _ from words.pc, ready.pc]
  simp only [BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
noncomputable def callerReverseSetup {base : Addr} (call : Invocation base) :
    SegmentAccess lengthReverseSetupImage lengthReverseSetup call.lengthStored call.reverseEntry := by
  have cert : Nonempty (StoredTrace call) := by
    obtain ⟨es, trace⟩ := callerLengthStored_trace call
    exact ⟨⟨es, trace⟩⟩
  let path := (Classical.choice cert).path
  have code := (call.codeSlice image 384 310 (by decide) (by decide) (by decide +kernel) call.caller.code.finalCode).native path
  have pc := storedPC call
  have even : call.lengthStored.pc.toNat % 2 = 0 := by
    rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 164 (forwardEven _ 384 (by omega) (by decide)) (by decide)
  have split : image.take 55 ++ lengthReverseSetupImage ++ image.drop 57 = image := by decide +kernel
  exact segmentFromLoadedText (base + 384#64) (image.take 55) lengthReverseSetupImage (image.drop 57)
    lengthReverseSetup pc even (by rw [split]; exact code.loaded) 310 code.ram code.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

theorem callerReverseSetup_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.reverseEntry := by
  obtain ⟨_, prior⟩ := callerLengthStored_trace call
  have done := borrowedSegment_observed (callerReverseSetup call) (by decide +kernel) (by decide +kernel)
    lengthReverseSetup_decode (call.scoped.preserved prior.permissions)
  exact ⟨_, prior.append done⟩

set_option maxRecDepth 8192 in
theorem callerReverseMemory {base : Addr} (call : Invocation base) :
    SHALengthReverseMemory (base + 384#64) call.reverseEntry := by
  let u := call.lengthStored
  let t := call.reverseEntry
  have k := callerLengthStoreArgs call
  have words := Crypto.SHA512OneShot.RISCV64.runLengthStores_effect call.lengthStoreStart k.index 8 (by decide)
  have controls := reverseSetup_view u
  have pc : t.pc = base + 384#64 + 170#64 := by
    rw [show t.pc = _ from controls.2.2.2.1, storedPC call, BitVec.add_assoc]
    rfl
  have writeBase : t.reg 28#5 = call.floor + 1048#64 := by
    rw [show t.reg 28#5 = _ from controls.2.1, show u.reg 18#5 = _ from words.buffer,
      k.buffer, (callerLengthGeometry call).buffer, BitVec.add_assoc]
    rfl
  obtain ⟨_, path⟩ := callerReverseSetup_trace call
  have frameRAM := call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))
  have text := (call.codeSlice image 384 310 (by decide) (by decide +kernel) (by decide +kernel) call.caller.code.finalCode).native path
  refine ⟨text, pc, ?_, controls.1, ?_, ?_, ?_⟩
  · rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 170 (forwardEven _ 384 (by omega) (by decide)) (by decide)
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

noncomputable def callerLengthPlacement {base : Addr} (call : Invocation base) : LengthPlacement call.lengthEntry :=
  ⟨callerLengthSetupPlacement call, callerLengthStorePlacement call, callerReverseSetup call,
    seedLengthReverse_fromMemory (callerReverseMemory call)⟩

theorem callerLengthWritten_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es (writeEncodedLength call.lengthEntry) := by
  obtain ⟨_, before⟩ := callerLengthEntry_trace call
  have grants := call.scoped.preserved before.permissions
  let native := callerLengthPlacement call
  obtain ⟨_, wrote, _, _, _⟩ := writeLength_sailTracePublic native native grants grants ⟨rfl, fun _ _ => rfl⟩
    call.countWord call.countWord (callerLengthFound call) (callerLengthFound call)
  exact ⟨_, before.append wrote⟩

end Crypto.SHA512OneShot.RISCV64
