import Proofs.SHA512OneShot.RISCV64CallerPaddingSail
import Proofs.SHA512OneShot.RISCV64FinalizeBlocksSail
import Proofs.SHA512OneShot.RISCV64FinalCompressionAdmission

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.Poly1305.RISCV64 (Op execute dataEvents aligned_add)
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Digest (tailCount)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace borrowedSegment_observed
  segmentFromLoadedText forwardEven shaReadFromBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (logical_read_one)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.final

abbrev Invocation.padded {base : Addr} (call : Invocation base) := padBlock call.finalEntered call.tail

abbrev Invocation.optionalEntry {base : Addr} (call : Invocation base) := padExtraEntry call.padded

set_option maxRecDepth 8192 in
theorem callerPadded_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.padded := by
  obtain ⟨_, first⟩ := callerFinalEntered_trace call
  have rights := call.scoped.preserved first.permissions
  have placement := callerPaddingPlacement call
  have count := (finalEntryGeometry call).data.length
  obtain ⟨_, done, _, _⟩ := padBlock_sailTracePublic call.countWord placement placement rights rights
    ⟨rfl, fun _ _ => rfl⟩ count count
  rw [callerTailSize call] at done
  exact ⟨_, first.append done⟩

theorem callerPaddedEffect {base : Addr} (call : Invocation base) :
    PaddedBlock call.finalEntered call.padded call.tail := by
  have result := padBlock_effect call.finalEntered call.countWord (finalEntryGeometry call).data.length
  rw [callerTailSize call] at result
  exact result

theorem callerPaddedCount {base : Addr} (call : Invocation base) :
    call.padded.mem.read64 (call.padded.reg 8#5 + 64#64) = call.countWord := by
  have h := padBlock_preservesCount call.finalEntered call.countWord (finalEntryGeometry call).data.length
  rwa [callerTailSize call] at h

private structure PadTrace {base : Addr} (call : Invocation base) where
  events : List (List Crypto.RISCV64.Access)
  path : BorrowedSailTrace call.memory.scope.protected call.view events call.padded

private theorem decision_data (s : CPU) :
    dataEvents seedFinalChooseBlock s = [.read (s.reg 8#5 + 64#64) .double] := by
  simp (config := {decide := true}) [seedFinalChooseBlock, dataEvents, scalar, Op.step, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

set_option maxRecDepth 8192 in
noncomputable def callerPadDecisionPlacement {base : Addr} (call : Invocation base) :
    SegmentAccess seedFinalChooseBlockImage seedFinalChooseBlock call.padded (padDecision call.padded) := by
  have hasTrace : Nonempty (PadTrace call) := by
    obtain ⟨es, trace⟩ := callerPadded_trace call
    exact ⟨⟨es, trace⟩⟩
  let path := (Classical.choice hasTrace).path
  have f := finalEntryGeometry call
  have mark := callerPaddedEffect call
  have pc : call.padded.pc = base + 384#64 + 78#64 := by
    rw [mark.cursor, f.pc]
    simp only [BitVec.add_assoc]
    rfl
  have even : call.padded.pc.toNat % 2 = 0 := by
    rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 78 (forwardEven _ 384 (by omega) (by decide)) (by decide)
  have table := (call.codeSlice image 384 310 (by decide) (by decide) (by decide +kernel) call.caller.code.finalCode).native path
  have split : image.take 29 ++ seedFinalChooseBlockImage ++ image.drop 33 = image := by decide +kernel
  have whereCount : call.padded.reg 8#5 + 64#64 = call.floor + 928#64 := by
    rw [mark.context, f.context, BitVec.add_assoc]
    rfl
  have frameRAM := call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))
  have aligned : call.floor.toNat % 8 = 0 := by
    have h : (call.view.reg 2#5).toNat % 16 = 0 := call.caller.stackAligned
    unfold Invocation.floor
    rw [BitVec.toNat_sub]
    change (2^64 - 1184 + (call.view.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  have grant (a : Access) (seen : a ∈ dataEvents seedFinalChooseBlock call.padded) :
      a.permitted call.padded.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [decision_data, List.mem_singleton] at seen
    subst a
    rw [show (Access.read (call.padded.reg 8#5 + 64#64) .double) = .read (call.floor + 928#64) .double from
      congrArg (fun p => Access.read p .double) whereCount]
    simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨aligned_add _ _ aligned (by decide), ?_⟩,
      frameRAM.offset (k := 928) (size := 8) (by change 928 + 8 ≤ 1184; decide) (by decide)⟩
    apply path.keepsRead _ 8
    apply shaReadFromBytes
    intro j hj
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 928 = 928#64 from rfl, ← BitVec.ofNat_add]
    exact logical_read_one call.caller.memory (.inr (.inr (.inl (caller_region_contains_offset _
      call.caller.memory.frameValid _ (by change 928 + j < 1184; omega)))))
  exact segmentFromLoadedText (base + 384#64) (image.take 29) seedFinalChooseBlockImage (image.drop 33)
    seedFinalChooseBlock pc even (by rw [split]; exact table.loaded) 310 table.ram table.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grant a h).1) (fun a h => (grant a h).2)

theorem callerPadDecision_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es (padDecision call.padded) := by
  obtain ⟨_, prior⟩ := callerPadded_trace call
  have go := borrowedSegment_observed (callerPadDecisionPlacement call) (by decide +kernel) (by decide +kernel)
    finalChooseBlock_decode (call.scoped.preserved prior.permissions)
  exact ⟨_, prior.append go⟩

private structure DecisionTrace {base : Addr} (call : Invocation base) where
  events : List (List Crypto.RISCV64.Access)
  path : BorrowedSailTrace call.memory.scope.protected call.view events (padDecision call.padded)

theorem callerExtraCallPC {base : Addr} (call : Invocation base) (long : 112 ≤ call.tail) :
    (padDecision call.padded).pc = base + 384#64 + 94#64 := by
  have ctrl := paddingDecision_effect call.padded call.countWord (callerPaddedCount call)
  have test : ¬ (call.countWord &&& 127#64) < 112#64 := by rw [BitVec.lt_def, tailCount, callerTailSize call]; exact Nat.not_lt_of_ge long
  rw [show (padDecision call.padded).pc = _ from ctrl.cursor, if_neg test, (callerPaddedEffect call).cursor, (finalEntryGeometry call).pc]
  simp only [BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
noncomputable def callerExtraCallPlacement {base : Addr} (call : Invocation base) (long : 112 ≤ call.tail) :
    SegmentAccess extraBlockCallImage extraBlockCall (padDecision call.padded) call.optionalEntry := by
  have hasTrace : Nonempty (DecisionTrace call) := by
    obtain ⟨es, trace⟩ := callerPadDecision_trace call
    exact ⟨⟨es, trace⟩⟩
  let path := (Classical.choice hasTrace).path
  have code := (call.codeSlice image 384 310 (by decide) (by decide) (by decide +kernel) call.caller.code.finalCode).native path
  have pc := callerExtraCallPC call long
  have even : (padDecision call.padded).pc.toNat % 2 = 0 := by
    rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 94 (forwardEven _ 384 (by omega) (by decide)) (by decide)
  have split : image.take 33 ++ extraBlockCallImage ++ image.drop 37 = image := by decide +kernel
  exact segmentFromLoadedText (base + 384#64) (image.take 33) extraBlockCallImage (image.drop 37)
    extraBlockCall pc even (by rw [split]; exact code.loaded) 310 code.ram code.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

theorem callerExtraCall_trace {base : Addr} (call : Invocation base) (long : 112 ≤ call.tail) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.optionalEntry := by
  obtain ⟨_, prior⟩ := callerPadDecision_trace call
  have go := borrowedSegment_observed (callerExtraCallPlacement call long) (by decide +kernel) (by decide +kernel)
    extraBlockCall_sailDecode (call.scoped.preserved prior.permissions)
  exact ⟨_, prior.append go⟩

end Crypto.SHA512OneShot.RISCV64
