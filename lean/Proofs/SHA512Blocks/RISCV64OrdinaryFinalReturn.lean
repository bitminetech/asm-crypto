import Proofs.SHA512Blocks.RISCV64OrdinaryDigest

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)

open Crypto.Ed25519.PublicKey.RISCV64 (CallerText shaReadFromBytes segmentFromLoadedText forwardEven
  BorrowedSailTrace BorrowedPhase borrowedSegment_observed)
open Crypto.Keccak256 (byteLength logical_read_one)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private abbrev image := Crypto.SHA512CallerRebindImage.RISCV64.final
private abbrev imageBytes := byteLength image + 2

structure OrdinaryFinalReturnMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base imageBytes s
  pc : s.pc = base + 286#64
  even : s.pc.toNat % 2 = 0
  aligned : (s.reg 2#5).toNat % 8 = 0
  ram : RAMWindow (s.reg 2#5) 104
  read : ∀ j < 104, s.mem.canRead (s.reg 2#5 + BitVec.ofNat 64 j) 1 = true

set_option maxRecDepth 8192 in
theorem ordinaryFinalReturn_fromMemory {base : Addr} {s : CPU} (entry : OrdinaryFinalReturnMemory base s) :
    Part seedFinalizeReturnImage (callerLeave 0) s := by
  have split : image.take 95 ++ seedFinalizeReturnImage = image := List.take_append_drop 95 _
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
  exact segmentFromLoadedText base (image.take 95) seedFinalizeReturnImage [] (callerLeave 0) entry.pc entry.even
    (by rw [List.append_nil, split]; exact entry.text.loaded) imageBytes entry.text.ram entry.text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grants a h).1) (fun a h => (grants a h).2)



abbrev ordinaryFinalStatus {base : Addr} (c : Invocation base) :=
  execute seedFinalizeStatus (emitted (lengthEntry c))

set_option maxRecDepth 8192 in
theorem ordinaryEmittedGeometry {base : Addr} (c : Invocation base) :
    (emitted (lengthEntry c)).pc = base + 464#64 + 284#64 ∧
    (emitted (lengthEntry c)).reg 2#5 = c.memory.frame.base + 752#64 := by
  have geo := ordinaryDigestGeometry c
  have memory := ordinaryDigestMemory c
  have effect := emitDigest_effect _ geo.index memory.disjoint 8 (by decide)
  refine ⟨?_, effect.stack.trans geo.stack⟩
  change (emitDigest (lastDigest (lengthEntry c)) 8).pc = _
  rw [effect.pc, geo.pc, if_neg (by decide : ¬ (8 : Nat) < 8)]
  simp only [BitVec.add_assoc]
  rfl

private structure FinalBodyTrace {base : Addr} (call : Invocation base) where
  events : List (List Crypto.RISCV64.Access)
  path : BorrowedSailTrace call.memory.scope.protected call.view events (emitted (lengthEntry call))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
noncomputable def ordinaryFinalStatusPlacement {base : Addr} (call : Invocation base) :
    SegmentAccess seedFinalizeStatusImage seedFinalizeStatus (emitted (lengthEntry call)) (ordinaryFinalStatus call) := by
  have result : Nonempty (FinalBodyTrace call) := by
    obtain ⟨es, trace⟩ := ordinaryDigestEmitted_borrowed call
    exact ⟨⟨es, trace⟩⟩
  let path := (Classical.choice result).path
  have text := (call.codeSlice image 464 imageBytes (by decide +kernel) (by decide +kernel) (by unfold imageBytes; omega) call.caller.code.finalCode).native path
  have pc := (ordinaryEmittedGeometry call).1
  have even : (emitted (lengthEntry call)).pc.toNat % 2 = 0 := by
    rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 284 (forwardEven _ 464 (by omega) (by decide)) (by decide)
  have split : image.take 94 ++ seedFinalizeStatusImage ++ image.drop 95 = image := by decide +kernel
  exact segmentFromLoadedText (base + 464#64) (image.take 94) seedFinalizeStatusImage (image.drop 95)
    seedFinalizeStatus pc even (by rw [split]; exact text.loaded) imageBytes text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

theorem ordinaryFinalStatus_borrowed {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es (ordinaryFinalStatus call) := by
  obtain ⟨_, prior⟩ := ordinaryDigestEmitted_borrowed call
  have status := borrowedSegment_observed (ordinaryFinalStatusPlacement call) (by decide +kernel) (by decide +kernel)
    seedFinalizeStatus_decode (call.scoped.preserved prior.permissions)
  exact ⟨_, prior.append status⟩

theorem ordinaryFinalFrameAligned {base : Addr} (call : Invocation base) : call.memory.frame.base.toNat % 8 = 0 := by
  have h : (call.view.reg 2#5).toNat % 16 = 0 := call.caller.stackAligned
  change (call.view.reg 2#5 - 1184#64).toNat % 8 = 0
  rw [BitVec.toNat_sub]
  change (2^64 - 1184 + (call.view.reg 2#5).toNat) % 2^64 % 8 = 0
  omega

theorem ordinaryFinalFrameRAM {base : Addr} (call : Invocation base) : RAMWindow call.memory.frame.base 1184 :=
  call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))

theorem ordinaryFinalFrameReadable {base : Addr} (call : Invocation base) {s : CPU} {events}
    (trace : BorrowedSailTrace call.memory.scope.protected call.view events s) (off : Nat) (fit : off < 1184) :
    s.mem.canRead (call.memory.frame.base + BitVec.ofNat 64 off) 1 = true :=
  trace.keepsRead _ 1 (logical_read_one call.caller.memory (.inr (.inr (.inl
    (caller_region_contains_offset _ call.caller.memory.frameValid off fit)))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem ordinaryFinalReturnMemory {base : Addr} (call : Invocation base) :
    OrdinaryFinalReturnMemory (base + 464#64) (ordinaryFinalStatus call) := by
  have body :=  ordinaryEmittedGeometry call
  have status := seedFinalizeStatus_effect (emitted (lengthEntry call))
  have pc : (ordinaryFinalStatus call).pc = base + 464#64 + 286#64 := by
    rw [show (ordinaryFinalStatus call).pc = _ from status.2.2.2, body.1, BitVec.add_assoc]
    rfl
  have stack : (ordinaryFinalStatus call).reg 2#5 = call.memory.frame.base + 752#64 := status.2.1.trans body.2
  obtain ⟨_, trace⟩ := ordinaryFinalStatus_borrowed call
  have code := (call.codeSlice image 464 imageBytes (by decide +kernel) (by decide +kernel) (by unfold imageBytes; omega) call.caller.code.finalCode).native trace
  refine ⟨code, pc, ?_, ?_, ?_, ?_⟩
  · rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 286 (forwardEven _ 464 (by omega) (by decide)) (by decide)
  · rw [stack]
    exact aligned_add _ _ (ordinaryFinalFrameAligned call) (by decide)
  · rw [stack]
    exact (ordinaryFinalFrameRAM call).offset (k := 752) (size := 104) (by decide) (by decide)
  · intro j fit
    rw [stack, BitVec.add_assoc, ← show BitVec.ofNat 64 752 = 752#64 from rfl, ← BitVec.ofNat_add]
    exact ordinaryFinalFrameReadable call trace _ (by omega)


theorem ordinaryFinalReturn_borrowed {base : Addr} (c : Invocation base) :
    BorrowedPhase c.memory.scope.protected c.view
      (execute (callerLeave 0) (ordinaryFinalStatus c)) := by
  obtain ⟨_, prior⟩ := ordinaryFinalStatus_borrowed c
  have last := borrowedSegment_observed (ordinaryFinalReturn_fromMemory (ordinaryFinalReturnMemory c))
    seedFinalize_leave_checked.1 seedFinalize_leave_checked.2 seedFinalizeLeave_decode
    (c.scoped.preserved prior.permissions)
  exact ⟨_, prior.append last⟩

end Crypto.SHA512Blocks.RISCV64.Caller
