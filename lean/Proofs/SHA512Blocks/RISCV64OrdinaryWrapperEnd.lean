import Proofs.SHA512Blocks.RISCV64OrdinaryFinalABI
import Proofs.SHA512Block.SailSHA512SeedWrapperStatusDecode
import Proofs.SHA512Block.SailSHA512SeedWrapperReturnDecode

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)

open Crypto.Keccak256 (byteLength)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText forwardEven shaReadFromBytes segmentFromLoadedText
  BorrowedSailTrace BorrowedPhase borrowedSegment_observed borrowedSegment_matchedPublic_count
  scalarReturn_observedPublic observePolyCode_length)

private theorem ordinaryWrapper_status_checked :
    checkFragment seedWrapperStatusImage 0 seedFinalizeStatus = true ∧
      (seedWrapperStatusImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

private theorem ordinaryWrapperStatus_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedWrapperStatusImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedWrapperStatusImage m n := by
  apply sha512seedwrapperstatusDecodeAtStarts m profile
  have indexes : List.range seedWrapperStatusImage.length = checkedSHA512SeedWrapperStatusStarts :=
    Option.some.inj sha512seedwrapperstatusDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem ordinaryWrapper_leave_checked :
    checkFragment seedWrapperReturn 0 (callerLeave 208) = true ∧
      (seedWrapperReturn.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

private theorem ordinaryWrapperLeave_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedWrapperReturn.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedWrapperReturn m n := by
  apply sha512seedwrapperreturnDecodeAtStarts m profile
  have indexes : List.range seedWrapperReturn.length = checkedSHA512SeedWrapperReturnStarts :=
    Option.some.inj sha512seedwrapperreturnDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private abbrev image := Crypto.SHA512CallerRebindImage.RISCV64.entry
private abbrev imageBytes := byteLength image + 2

structure OrdinaryWrapperReturnMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base imageBytes s
  pc : s.pc = base + 54#64
  even : s.pc.toNat % 2 = 0
  stack : RAMWindow (s.reg 2#5 + 208#64) 104
  aligned : (s.reg 2#5 + 208#64).toNat % 8 = 0
  read : ∀ j < 104, s.mem.canRead (s.reg 2#5 + 208#64 + BitVec.ofNat 64 j) 1 = true

structure OrdinaryWrapperReturnAccess (s : CPU) where
  status : Part seedWrapperStatusImage seedFinalizeStatus s
  leave : Part seedWrapperReturn (callerLeave 208) (execute seedFinalizeStatus s)

set_option maxRecDepth 8192 in
theorem ordinaryWrapperReturn_fromMemory {base : Addr} {s : CPU} (entry : OrdinaryWrapperReturnMemory base s) :
    OrdinaryWrapperReturnAccess s := by
  let exit := execute seedFinalizeStatus s
  have split : image.take 24 ++ seedWrapperStatusImage ++ image.drop 25 = image := by decide +kernel
  have status : Part seedWrapperStatusImage seedFinalizeStatus s :=
    segmentFromLoadedText base (image.take 24) seedWrapperStatusImage (image.drop 25) seedFinalizeStatus
      entry.pc entry.even (by rw [split]; exact entry.text.loaded) imageBytes entry.text.ram entry.text.exec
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
      exitPC even (by rw [List.append_nil, separate]; exact text.loaded) imageBytes text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (fun a h => (grants a h).1) (fun a h => (grants a h).2)
  exact ⟨status, leave⟩

set_option maxRecDepth 8192 in
theorem ordinaryWrapperReturnMemory {base : Addr} (call : Invocation base) :
    OrdinaryWrapperReturnMemory base (ordinaryFinalOut call) := by
  let out := ordinaryFinalOut call
  let root := call.memory.frame.base
  have abi := ordinaryFinalABI call
  have pc : out.pc = base + 54#64 := abi.returns.trans (ordinaryFinalEntry call).link
  have stack : out.reg 2#5 + 208#64 = root + 1072#64 := by
    rw [show out.reg 2#5 = _ from abi.stack, (ordinaryFinalEntry call).stack]
    change (call.view.reg 2#5 - 320#64) + 208#64 = call.view.reg 2#5 - 1184#64 + 1072#64
    rw [show 320#64 = 112#64 + 208#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel,
      show 1184#64 = 112#64 + 1072#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  obtain ⟨_, path⟩ := ordinaryFinalReturn_borrowed call
  have table := (call.codeSlice image 0 imageBytes (by decide +kernel) (by decide +kernel) (by unfold imageBytes; omega)
    (by simpa only [BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl] using call.caller.code.entryCode)).native path
  have text : CallerText image base imageBytes out := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using table
  refine ⟨text, pc, ?_, ?_, ?_, ?_⟩
  · rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 54 (by omega) (by decide)
  · rw [stack]
    exact (ordinaryFinalFrameRAM call).offset (k := 1072) (size := 104) (by decide) (by decide)
  · rw [stack]
    exact aligned_add _ _ (ordinaryFinalFrameAligned call) (by decide)
  · intro j h
    rw [stack, BitVec.add_assoc, ← show BitVec.ofNat 64 1072 = 1072#64 from rfl, ← BitVec.ofNat_add]
    exact ordinaryFinalFrameReadable call path _ (by omega)


set_option maxRecDepth 16384 in
theorem ordinaryWrapper_borrowed {base : Addr} (c : Invocation base) :
    BorrowedPhase c.memory.scope.protected c.view (arbitraryDone c.view c.message.bytes.size) := by
  obtain ⟨_, prior⟩ := ordinaryFinalReturn_borrowed c
  let close := ordinaryWrapperReturn_fromMemory (ordinaryWrapperReturnMemory c)
  have status := borrowedSegment_observed close.status ordinaryWrapper_status_checked.1 ordinaryWrapper_status_checked.2
    ordinaryWrapperStatus_decode (c.scoped.preserved prior.permissions)
  have middle := prior.append status
  have done := borrowedSegment_observed close.leave ordinaryWrapper_leave_checked.1 ordinaryWrapper_leave_checked.2
    ordinaryWrapperLeave_decode (c.scoped.preserved middle.permissions)
  exact ⟨_, middle.append done⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3300000 in
theorem ordinaryWrapperMatched {base : Addr} (a b : Invocation base)
    (sp : a.view.reg 2#5 = b.view.reg 2#5) (descriptor : a.view.reg 10#5 = b.view.reg 10#5)
    (output : a.view.reg 11#5 = b.view.reg 11#5) (offset : a.message.offset = b.message.offset)
    (length : a.message.bytes.size = b.message.bytes.size) :
    ∃ events,
      BorrowedSailTrace a.memory.scope.protected a.view events (arbitraryDone a.view a.message.bytes.size) ∧
      BorrowedSailTrace b.memory.scope.protected b.view events (arbitraryDone b.view b.message.bytes.size) ∧
      events.length ≤ 16400 * (a.message.bytes.size / 128) + 44976 := by
  obtain ⟨_, beforeA, beforeB, prior⟩ := ordinaryFinalMatched a b sp descriptor output offset length
  let x := ordinaryWrapperReturnMemory a
  let y := ordinaryWrapperReturnMemory b
  let aClose := ordinaryWrapperReturn_fromMemory x
  let bClose := ordinaryWrapperReturn_fromMemory y
  let known := (publicPath seedFinalizeStatus [0, 2]).getD []
  have stackAt (c : Invocation base) : (ordinaryFinalOut c).reg 2#5 = c.view.reg 2#5 - 320#64 :=
    (ordinaryFinalABI c).stack.trans (ordinaryFinalEntry c).stack
  have same : PublicFlow [0, 2] (ordinaryFinalOut a) (ordinaryFinalOut b) := by
    refine ⟨x.pc.trans y.pc.symm, ?_⟩
    intro r h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact (stackAt a).trans ((congrArg (· - 320#64) sp).trans (stackAt b).symm)
  have flow : publicPath seedFinalizeStatus [0, 2] = some known := by decide +kernel
  obtain ⟨_, statusA, statusB, equal, n⟩ := borrowedSegment_matchedPublic_count
    aClose.status bClose.status (a.scoped.preserved beforeA.permissions) (b.scoped.preserved beforeB.permissions)
    ordinaryWrapper_status_checked.1 ordinaryWrapper_status_checked.2 ordinaryWrapperStatus_decode flow same
  have subset : ∀ r, r ∈ ([0, 2] : List Crypto.RISCV64.Reg) → r ∈ known := by decide +kernel
  have closeSame : PublicFlow [0, 2] (execute seedFinalizeStatus (ordinaryFinalOut a))
      (execute seedFinalizeStatus (ordinaryFinalOut b)) := ⟨equal.pc, fun r h => equal.regs r (subset r h)⟩
  have shape : (callerLeave 208).dropLast ++ [Crypto.SHA512Block.RISCV64.scalar .ret 2] = callerLeave 208 := by decide +kernel
  have check : (publicPath (callerLeave 208).dropLast [0, 2]).isSome = true := by decide +kernel
  have trace := scalarReturn_observedPublic closeSame check
  rw [shape] at trace
  have throughA := beforeA.append statusA
  have throughB := beforeB.append statusB
  have retA := borrowedSegment_observed aClose.leave ordinaryWrapper_leave_checked.1 ordinaryWrapper_leave_checked.2
    ordinaryWrapperLeave_decode (a.scoped.preserved throughA.permissions)
  have retB := borrowedSegment_observed bClose.leave ordinaryWrapper_leave_checked.1 ordinaryWrapper_leave_checked.2
    ordinaryWrapperLeave_decode (b.scoped.preserved throughB.permissions)
  refine ⟨_, throughA.append retA, throughB.append (trace.symm ▸ retB), ?_⟩
  simp only [List.length_append, n, observePolyCode_length]
  have budget : seedFinalizeStatus.length + (callerLeave 208).length ≤ 20 := by decide +kernel
  omega

end Crypto.SHA512Blocks.RISCV64.Caller
