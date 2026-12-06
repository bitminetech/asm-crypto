import Proofs.SHA512OneShot.RISCV64CallerFinalCompress
import Proofs.SHA512OneShot.RISCV64WrapperAdmission
import Proofs.Ed25519PublicKey.RISCV64SHADigestAdmission

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.Poly1305.RISCV64 (aligned_add)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (SHADigestMemory seedSHADigest_fromMemory shaReadFromBytes
  BorrowedSailTrace segmentFromLoadedText forwardEven borrowedSegment_observed)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (logical_read_one logical_write_one)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.final

abbrev Invocation.digestEntry {base : Addr} (call : Invocation base) := digestStart call.lengthEntry

private structure LastReturnTrace {base : Addr} (call : Invocation base) where
  events : List (List Crypto.RISCV64.Access)
  path : BorrowedSailTrace call.memory.scope.protected call.view events call.lastReturned

set_option maxRecDepth 8192 in
noncomputable def callerDigestReset {base : Addr} (call : Invocation base) :
    SegmentAccess digestResetImage digestReset call.lastReturned call.digestEntry := by
  have found : Nonempty (LastReturnTrace call) := by
    obtain ⟨es, trace⟩ := callerFinalCompressed_trace call
    exact ⟨⟨es, trace⟩⟩
  let path := (Classical.choice found).path
  have code := (call.codeSlice image 384 310 (by decide) (by decide) (by decide +kernel) call.caller.code.finalCode).native path
  have pc := callerFinalReturnedPC call
  have even : call.lastReturned.pc.toNat % 2 = 0 := by
    rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 232 (forwardEven _ 384 (by omega) (by decide)) (by decide)
  have split : image.take 76 ++ digestResetImage ++ image.drop 77 = image := by decide +kernel
  exact segmentFromLoadedText (base + 384#64) (image.take 76) digestResetImage (image.drop 77) digestReset
    pc even (by rw [split]; exact code.loaded) 310 code.ram code.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

theorem callerDigestReset_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.digestEntry := by
  obtain ⟨_, prior⟩ := callerFinalCompressed_trace call
  have done := borrowedSegment_observed (callerDigestReset call) (by decide +kernel) (by decide +kernel)
    digestReset_decode (call.scoped.preserved prior.permissions)
  exact ⟨_, prior.append done⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem callerDigestMemory {base : Addr} (call : Invocation base) :
    SHADigestMemory (base + 384#64) call.digestEntry := by
  let out := call.digestEntry
  let root := call.floor
  let final := call.lengthEntry
  let dst := call.memory.digest
  have native := finalCompressorsFromCaller call
  have ready := (wrapperFromCaller call).final
  have shape := digestReset_effect call.lastReturned
  have compressor := runCompressor_one call.lastCall _ native.last
  have here : out.pc = base + 384#64 + 234#64 := by
    rw [show out.pc = _ from shape.pc, callerFinalReturnedPC call, BitVec.add_assoc]
    rfl
  have hash : out.reg 8#5 = root + 864#64 := shape.context.trans ((compressor.saved 1).trans native.lastHash)
  have output : out.reg 9#5 = dst.base := shape.destination.trans ((compressor.saved 2).trans native.lastDest)
  have frameRAM := call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))
  have digestRAM := call.spanRAM dst call.caller.memory.digestValid (by change 0 < 64; decide)
    (fun p h => .inr (.inl h))
  have rootAligned : root.toNat % 8 = 0 := by
    have h : (call.view.reg 2#5).toNat % 16 = 0 := call.caller.stackAligned
    change (call.view.reg 2#5 - 1184#64).toNat % 8 = 0
    rw [BitVec.toNat_sub]
    change (2^64 - 1184 + (call.view.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  obtain ⟨_, path⟩ := callerDigestReset_trace call
  have text := (call.codeSlice image 384 310 (by decide) (by decide) (by decide +kernel) call.caller.code.finalCode).native path
  refine ⟨text, here, ?_, shape.index, ?_, ?_, output.symm ▸ digestRAM, ?_, ?_, ?_⟩
  · rw [here]
    have h := call.caller.imageAligned
    exact forwardEven _ 234 (forwardEven _ 384 (by omega) (by decide)) (by decide)
  · have disjoint := ready.digestSeparate
    simpa only [callerTailSize call] using disjoint
  · rw [hash]
    exact frameRAM.offset (k := 864) (size := 64) (by change 864 + 64 ≤ 1184; decide) (by decide)
  · rw [hash]
    exact aligned_add _ _ rootAligned (by decide)
  · intro i hi
    rw [hash]
    apply path.keepsRead _ 8
    apply shaReadFromBytes
    intro j hj
    rw [wordOffset, BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 864 = 864#64 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact logical_read_one call.caller.memory (.inr (.inr (.inl (caller_region_contains_offset _
      call.caller.memory.frameValid _ (by change 864 + (8 * i + j) < 1184; omega)))))
  · intro i hi
    rw [output]
    change out.mem.allPerm (fun p => p.w && !p.x) _ 1 = true
    rw [allPerm_eq_of_perm path.permissions]
    exact logical_write_one call.caller.memory (.inl (caller_region_contains_offset _ call.caller.memory.digestValid i hi))

noncomputable def callerFinalDigestPlacement {base : Addr} (call : Invocation base) :
    FinalDigestPlacement call.lengthEntry :=
  ⟨callerLengthPlacement call, callerFinalCompressCall call, callerFinalCompression call,
    callerDigestReset call, (seedSHADigest_fromMemory (callerDigestMemory call)).1⟩

end Crypto.SHA512OneShot.RISCV64
