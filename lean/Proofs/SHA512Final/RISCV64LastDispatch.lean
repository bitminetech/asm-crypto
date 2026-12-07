import Proofs.SHA512Final.RISCV64LengthReplay
import Proofs.SHA512Blocks.RISCV64OrdinaryLastDispatch

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width Instruction)
open Crypto.Reference.SHA512Final (Input)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Blocks.RISCV64.Caller
open Crypto.SHA512OneShot.RISCV64 (writeEncodedLength writeEncodedLength_result)
open Crypto.Ed25519.PublicKey.RISCV64 (borrowedSegment_observed)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText BorrowedPhase forwardEven)
open Crypto.SHA512CallerRebindImage.RISCV64 (final)
open Crypto.Keccak256 (byteLength)

private theorem lastDispatch_data (s : CPU) :
    dataEvents shortCallCode s = [.write (s.reg 2#5 + 104#64) .double] := by
  simp (config := {decide := true}) [dataEvents, shortCallCode, storeCount, pointCount, shortDispatch, countDispatch,
    Crypto.SHA512Block.RISCV64.scalar, Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.reg]

structure LastDispatch (base : Addr) (root : CPU) (input : Input) where
  buffers : SegmentAccess passBuffersImage passBuffersCode (sealedLength (lengthReady root input)) (lastBuffers (lengthReady root input))
  call : SegmentAccess shortCallImage shortCallCode (lastBuffers (lengthReady root input)) (lastEntry (lengthReady root input))
  site : BlocksSite base root (lastEntry (lengthReady root input))
  link : (lastEntry (lengthReady root input)).reg 1#5 = base + 240#64
  one : (lastEntry (lengthReady root input)).mem.read64 ((lastEntry (lengthReady root input)).reg 12#5) = 1#64

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
noncomputable def last_dispatch {base root input} (entry : BorrowEntry base root input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope root.mem) : LastDispatch base root input := by
  let s := sealedLength (lengthReady root input)
  let ready := lastBuffers (lengthReady root input)
  let core := lastEntry (lengthReady root input)
  let start := lengthReady root input
  have geometry := length_geometry entry scope permissions
  have sealed : s = writeEncodedLength start := by
    unfold s sealedLength endianStart encodeDone encodeStart writeEncodedLength
      Crypto.SHA512OneShot.RISCV64.reverseStart Crypto.SHA512OneShot.RISCV64.lengthStart
    rw [← lengthSetupCore_effect]
  have result := writeEncodedLength_result start _ rfl
  have pc : s.pc = base + 226#64 := by
    rw [show s.pc = _ from (congrArg CPU.pc sealed).trans result.cursor, geometry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have stack : s.reg 2#5 = root.reg 2#5 - 112#64 :=
    (congrArg (fun u : CPU => u.reg 2#5) sealed).trans ((result.regs _ (.inr (.inr (.inr rfl)))).trans geometry.stack)
  have context : s.reg 8#5 = root.reg 10#5 :=
    (congrArg (fun u : CPU => u.reg 8#5) sealed).trans ((result.regs _ (.inl rfl)).trans geometry.context)
  have buffer : s.reg 18#5 = root.reg 10#5 + 72#64 :=
    (congrArg (fun u : CPU => u.reg 18#5) sealed).trans ((result.regs _ (.inr (.inr (.inl rfl)))).trans geometry.buffer)
  have even : s.pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven base 226 entry.aligned (by decide)
  have existsText : Nonempty (CallerText final base (byteLength final + 2) s) := by
    obtain ⟨_, path⟩ := length_written entry scope permissions
    exact ⟨(Classical.choice entry.text).native (sealed.symm ▸ path)⟩
  let text := Classical.choice existsText
  have split : final.take 74 ++ passBuffersImage ++ final.drop 77 = final := by decide +kernel
  have plain : dataEvents passBuffersCode s = [] := rfl
  have prepare : SegmentAccess passBuffersImage passBuffersCode s ready :=
    segmentFromLoadedText base (final.take 74) passBuffersImage (final.drop 77) passBuffersCode
      pc even (by rw [split]; exact text.loaded) (byteLength final + 2) text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (by rw [plain]; simp) (by rw [plain]; simp)
  have before := passBuffers_effect s
  have updated := text.segment prepare (by decide +kernel) rfl
  have readyPC : ready.pc = base + 232#64 := by
    rw [show ready.pc = _ from before.1, pc, BitVec.add_assoc]
    rfl
  have readyEven : ready.pc.toNat % 2 = 0 := by
    rw [show ready.pc = _ from before.1]
    exact forwardEven s.pc 6 even (by decide)
  have readySP : ready.reg 2#5 = root.reg 2#5 - 112#64 := before.2.1.trans stack
  have slotAt : ready.reg 2#5 + 104#64 = root.reg 2#5 - 112#64 + 104#64 :=
    congrArg (· + 104#64) readySP
  have aligned : (ready.reg 2#5 + 104#64).toNat % 8 = 0 := by
    rw [slotAt, BitVec.toNat_add, BitVec.toNat_sub]
    have initial := entry.stackAligned
    change (((2^64 - 112 + (root.reg 2#5).toNat) % 2^64 + 104) % 2^64) % 8 = 0
    omega
  obtain ⟨_, native⟩ := length_written entry scope permissions
  have grants (access : Access) (seen : access ∈ dataEvents shortCallCode ready) :
      access.permitted ready.mem = true ∧ RAMWindow access.span.1 access.span.2 := by
    rw [lastDispatch_data, List.mem_singleton] at seen
    subst access
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨aligned, ?_⟩, ?_⟩
    · rw [slotAt, show ready.mem = s.mem from before.2.2.2.2.2]
      apply (allPerm_true_iff _ _ _ _).mpr
      intro j good
      rw [sealed, native.permissions]
      exact (allPerm_true_iff _ _ _ _).mp entry.countWrite j good
    · simpa only [Access.span, Width.bytes, slotAt] using entry.countSlot
  have splitCall : final.take 77 ++ shortCallImage ++ final.drop 80 = final := by decide +kernel
  have call : SegmentAccess shortCallImage shortCallCode ready core :=
    segmentFromLoadedText base (final.take 77) shortCallImage (final.drop 80) shortCallCode
      readyPC readyEven (by rw [splitCall]; exact updated.loaded) (byteLength final + 2) updated.ram updated.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun e h => (grants e h).1) (fun e h => (grants e h).2)
  have effect := lastDispatch_effect ready
  have count : core.mem.read64 (core.reg 12#5) = 1#64 :=
    (countCall_effect ready 84#64).countWord.trans before.2.2.2.2.1
  have corePC : core.pc = base + 320#64 := by
    rw [show core.pc = _ from effect.1, readyPC, BitVec.add_assoc]
    rfl
  have link : core.reg 1#5 = base + 240#64 := by
    rw [show core.reg 1#5 = _ from effect.2.1, readyPC, BitVec.add_assoc]
    rfl
  exact ⟨prepare, call, ⟨corePC, effect.2.2.1.trans readySP,
    effect.2.2.2.1.trans (before.2.2.1.trans context),
    effect.2.2.2.2.1.trans (before.2.2.2.1.trans buffer),
    effect.2.2.2.2.2.1.trans (congrArg (· + 104#64) readySP)⟩, link, count⟩


set_option maxRecDepth 16384 in
theorem last_dispatch_replays {base root input} (entry : BorrowEntry base root input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope root.mem) :
    BorrowedPhase scope.protected root (lastEntry (lengthReady root input)) := by
  obtain ⟨_, prior⟩ := length_written entry scope permissions
  have sealed : sealedLength (lengthReady root input) = writeEncodedLength (lengthReady root input) := by
    unfold sealedLength endianStart encodeDone encodeStart writeEncodedLength
      Crypto.SHA512OneShot.RISCV64.reverseStart Crypto.SHA512OneShot.RISCV64.lengthStart
    rw [← lengthSetupCore_effect]
  let path := sealed.symm ▸ prior
  let gate := last_dispatch entry scope permissions
  have args := borrowedSegment_observed gate.buffers passBuffersCheck.1 passBuffersCheck.2 passBuffersBound
    (permissions.preserved path.permissions)
  have start := path.append args
  obtain ⟨_, call⟩ := BorrowedPhase.fromSeed (shortCall_borrowed _ gate.call)
    (permissions.preserved start.permissions)
  exact ⟨_, start.append call⟩

end Crypto.SHA512Final.RISCV64
