import Proofs.SHA512OneShot.RISCV64CallerClear
import Proofs.SHA512OneShot.RISCV64LengthStageSail

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.Poly1305.RISCV64 (execute dataEvents aligned_add)
open Crypto.Reference.SHA512Digest (firstPadBlock)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace borrowedSegment_observed segmentFromLoadedText forwardEven
  shaReadFromBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (logical_read_one)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.final

abbrev Invocation.lengthEntry {base : Addr} (call : Invocation base) := finalLengthEntry call.finalEntered call.tail

set_option maxRecDepth 8192 in
theorem callerLengthEntry_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.lengthEntry := by
  obtain ⟨_, prior⟩ := callerPadded_trace call
  have rights := call.scoped.preserved prior.permissions
  have place := callerPrepareLength call
  have data (h : 112 ≤ call.countWord.toNat % 128) :=
    (finalCompressorsFromCaller call).first (show 112 ≤ call.tail by rwa [← callerTailSize call])
  have count := callerPaddedCount call
  obtain ⟨_, done, _, _, _⟩ := prepareLength_sailTracePublic call.countWord
    (firstPadBlock call.message.bytes.data) (firstPadBlock call.message.bytes.data) place place rights rights
    ⟨rfl, fun _ _ => rfl⟩ count count data data
  rw [callerTailSize call] at done
  exact ⟨_, prior.append done⟩

structure CallerLengthGeometry {base : Addr} (call : Invocation base) : Prop where
  pc : call.lengthEntry.pc = base + 384#64 + 124#64
  context : call.lengthEntry.reg 8#5 = call.floor + 864#64
  buffer : call.lengthEntry.reg 18#5 = call.floor + 936#64
  stack : call.lengthEntry.reg 2#5 = call.floor + 752#64
  dst : call.lengthEntry.reg 9#5 = call.view.reg 11#5

set_option maxRecDepth 8192 in
theorem callerLengthGeometry {base : Addr} (call : Invocation base) : CallerLengthGeometry call := by
  have f := finalEntryGeometry call
  have pad := callerPaddedEffect call
  have launch := prepFinalLength_effect call.padded call.countWord (callerPaddedCount call)
    (firstPadBlock call.message.bytes.data) (fun h => (finalCompressorsFromCaller call).first (show 112 ≤ call.tail by rwa [← callerTailSize call]))
  rw [callerTailSize call] at launch
  refine ⟨?_, launch.context.trans (pad.context.trans f.context),
    launch.buffer.trans (pad.buffer.trans f.buffer), launch.stack.trans (pad.stack.trans f.sp),
    launch.output.trans (pad.output.trans f.output)⟩
  rw [show call.lengthEntry.pc = _ from launch.cursor, pad.cursor, f.pc]
  simp only [BitVec.add_assoc]
  rfl

private structure CallerLengthTrace {base : Addr} (call : Invocation base) where
  events : List (List Crypto.RISCV64.Access)
  path : BorrowedSailTrace call.memory.scope.protected call.view events call.lengthEntry

set_option maxRecDepth 8192 in
noncomputable def callerLengthSetupPlacement {base : Addr} (call : Invocation base) :
    SegmentAccess lengthSetupImage lengthSetupCore call.lengthEntry (lengthStart call.lengthEntry) := by
  have ready : Nonempty (CallerLengthTrace call) := by
    obtain ⟨es, trace⟩ := callerLengthEntry_trace call
    exact ⟨⟨es, trace⟩⟩
  let path := (Classical.choice ready).path
  have f := callerLengthGeometry call
  have code := (call.codeSlice image 384 310 (by decide) (by decide) (by decide +kernel) call.caller.code.finalCode).native path
  have even : call.lengthEntry.pc.toNat % 2 = 0 := by
    rw [f.pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 124 (forwardEven _ 384 (by omega) (by decide)) (by decide)
  have payload : call.lengthEntry.reg 8#5 + 64#64 = call.floor + 928#64 := by
    rw [f.context, BitVec.add_assoc]
    rfl
  have frameRAM := call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))
  have aligned : call.floor.toNat % 8 = 0 := by
    have h : (call.view.reg 2#5).toNat % 16 = 0 := call.caller.stackAligned
    change (call.view.reg 2#5 - 1184#64).toNat % 8 = 0
    rw [BitVec.toNat_sub]
    change (2^64 - 1184 + (call.view.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  have read (a : Access) (used : a ∈ dataEvents lengthSetupCore call.lengthEntry) :
      a.permitted call.lengthEntry.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    have access (s : CPU) : dataEvents lengthSetupCore s = [.read (s.reg 8#5 + 64#64) .double] := rfl
    rw [access, List.mem_singleton] at used
    subst a
    rw [show (Access.read (call.lengthEntry.reg 8#5 + 64#64) .double) = .read (call.floor + 928#64) .double from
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
  have split : image.take 43 ++ lengthSetupImage ++ image.drop 48 = image := by decide +kernel
  exact segmentFromLoadedText (base + 384#64) (image.take 43) lengthSetupImage (image.drop 48)
    lengthSetupCore f.pc even (by rw [split]; exact code.loaded) 310 code.ram code.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (fun a h => (read a h).1) (fun a h => (read a h).2)

theorem callerLengthSetup_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es (lengthStart call.lengthEntry) := by
  obtain ⟨_, prior⟩ := callerLengthEntry_trace call
  have done := borrowedSegment_observed (callerLengthSetupPlacement call) (by decide +kernel) (by decide +kernel)
    lengthSetup_decode (call.scoped.preserved prior.permissions)
  exact ⟨_, prior.append done⟩

end Crypto.SHA512OneShot.RISCV64
