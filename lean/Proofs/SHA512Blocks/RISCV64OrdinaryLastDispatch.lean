import Proofs.SHA512Blocks.RISCV64OrdinaryLengthReverse

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Access Width Instruction)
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

theorem lastDispatch_effect (s : CPU) :
    let ready := execute shortCallCode s
    ready.pc = s.pc + 88#64 ∧ ready.reg 1#5 = s.pc + 8#64 ∧ ready.reg 2#5 = s.reg 2#5 ∧
      ready.reg 10#5 = s.reg 10#5 ∧ ready.reg 11#5 = s.reg 11#5 ∧ ready.reg 12#5 = s.reg 2#5 + 104#64 ∧
      ready.mem = s.mem.write64 (s.reg 2#5 + 104#64) (s.reg 12#5) := by
  simp (config := {decide := true}) [shortCallCode, storeCount, pointCount, shortDispatch, countDispatch, execute,
    Crypto.SHA512Block.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.advance, CPU.put, CPU.write, CPU.reg,
    Crypto.RISCV64.Width.store, BitVec.add_assoc]

structure LastDispatch {base : Addr} (c : Invocation base) where
  buffers : SegmentAccess passBuffersImage passBuffersCode (sealedLength (lengthEntry c)) (lastBuffers (lengthEntry c))
  call : SegmentAccess shortCallImage shortCallCode (lastBuffers (lengthEntry c)) (lastEntry (lengthEntry c))
  pc : (lastEntry (lengthEntry c)).pc = base + 784#64
  link : (lastEntry (lengthEntry c)).reg 1#5 = base + 704#64
  stack : (lastEntry (lengthEntry c)).reg 2#5 = c.view.reg 2#5 - 432#64
  state : (lastEntry (lengthEntry c)).reg 10#5 = c.view.reg 2#5 - 320#64
  input : (lastEntry (lengthEntry c)).reg 11#5 = c.view.reg 2#5 - 320#64 + 72#64
  count : (lastEntry (lengthEntry c)).reg 12#5 = c.view.reg 2#5 - 432#64 + 104#64
  one : (lastEntry (lengthEntry c)).mem.read64 ((lastEntry (lengthEntry c)).reg 12#5) = 1#64

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
noncomputable def ordinaryLastDispatch {base : Addr} (c : Invocation base) : LastDispatch c := by
  let s := sealedLength (lengthEntry c)
  let ready := lastBuffers (lengthEntry c)
  let core := lastEntry (lengthEntry c)
  let start := lengthEntry c
  have geometry := ordinaryLengthGeometry c
  have sealed : s = writeEncodedLength start := by
    unfold s sealedLength endianStart encodeDone encodeStart writeEncodedLength
      Crypto.SHA512OneShot.RISCV64.reverseStart Crypto.SHA512OneShot.RISCV64.lengthStart
    rw [← lengthSetupCore_effect]
  have result := writeEncodedLength_result start _ rfl
  have pc : s.pc = base + 464#64 + 226#64 := by
    rw [show s.pc = _ from (congrArg CPU.pc sealed).trans result.cursor, geometry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have stack : s.reg 2#5 = c.view.reg 2#5 - 432#64 :=
    (congrArg (fun u : CPU => u.reg 2#5) sealed).trans ((result.regs _ (.inr (.inr (.inr rfl)))).trans geometry.stack)
  have context : s.reg 8#5 = c.view.reg 2#5 - 320#64 :=
    (congrArg (fun u : CPU => u.reg 8#5) sealed).trans ((result.regs _ (.inl rfl)).trans geometry.context)
  have buffer : s.reg 18#5 = c.view.reg 2#5 - 320#64 + 72#64 :=
    (congrArg (fun u : CPU => u.reg 18#5) sealed).trans ((result.regs _ (.inr (.inr (.inl rfl)))).trans geometry.buffer)
  have even : s.pc.toNat % 2 = 0 := by
    rw [pc, BitVec.add_assoc]
    exact forwardEven base 690 (by have := c.caller.imageAligned; omega) (by decide)
  have entrance := c.codeSlice final 464 (byteLength final + 2) (by decide +kernel) (by decide +kernel)
    (by omega) c.caller.code.finalCode
  have existsText : Nonempty (CallerText final (base + 464#64) (byteLength final + 2) s) := by
    obtain ⟨_, path⟩ := ordinaryLengthWritten_borrowed c
    exact ⟨entrance.native (sealed.symm ▸ path)⟩
  let text := Classical.choice existsText
  have split : final.take 74 ++ passBuffersImage ++ final.drop 77 = final := by decide +kernel
  have plain : dataEvents passBuffersCode s = [] := rfl
  have prepare : SegmentAccess passBuffersImage passBuffersCode s ready :=
    segmentFromLoadedText (base + 464#64) (final.take 74) passBuffersImage (final.drop 77) passBuffersCode
      pc even (by rw [split]; exact text.loaded) (byteLength final + 2) text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (by rw [plain]; simp) (by rw [plain]; simp)
  have before := passBuffers_effect s
  have updated := text.segment prepare (by decide +kernel) rfl
  have readyPC : ready.pc = base + 464#64 + 232#64 := by
    rw [show ready.pc = _ from before.1, pc, BitVec.add_assoc]
    rfl
  have readyEven : ready.pc.toNat % 2 = 0 := by
    rw [show ready.pc = _ from before.1]
    exact forwardEven s.pc 6 even (by decide)
  have readySP : ready.reg 2#5 = c.view.reg 2#5 - 432#64 := before.2.1.trans stack
  let slot := regionSlice c.memory.frame 856 8
  have fit : 856 + 8 ≤ c.memory.frame.bytes := by change 856 + 8 ≤ 1184; decide
  have valid := regionSlice_valid c.memory.frame 856 8 c.caller.memory.frameValid fit
  have inside (p : Addr) (hit : slot.Contains p) : c.memory.frame.Contains p :=
    regionSlice_inside c.memory.frame 856 8 c.caller.memory.frameValid fit p hit
  have write := c.spanWrite slot valid (fun p h => .inr (inside p h))
  have ram := c.spanRAM slot valid (by decide : 0 < 8) (fun p h => .inr (.inr (inside p h)))
  have slotAt : ready.reg 2#5 + 104#64 = slot.base := by
    rw [readySP]
    change c.view.reg 2#5 - 432#64 + 104#64 = c.view.reg 2#5 - 1184#64 + 856#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have aligned : (ready.reg 2#5 + 104#64).toNat % 8 = 0 := by
    rw [readySP]
    have a (p : Addr) : p - 432#64 + 104#64 = p - 328#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [a, BitVec.toNat_sub]
    have initial := c.caller.stackAligned
    change (2^64 - 328 + (c.cpu.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  obtain ⟨_, native⟩ := ordinaryLengthWritten_borrowed c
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
      exact (allPerm_true_iff _ _ _ _).mp write j good
    · simpa only [Access.span, Width.bytes, slotAt] using ram
  have splitCall : final.take 77 ++ shortCallImage ++ final.drop 80 = final := by decide +kernel
  have call : SegmentAccess shortCallImage shortCallCode ready core :=
    segmentFromLoadedText (base + 464#64) (final.take 77) shortCallImage (final.drop 80) shortCallCode
      readyPC readyEven (by rw [splitCall]; exact updated.loaded) (byteLength final + 2) updated.ram updated.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun e h => (grants e h).1) (fun e h => (grants e h).2)
  have effect := lastDispatch_effect ready
  have count : core.mem.read64 (core.reg 12#5) = 1#64 :=
    (countCall_effect ready 84#64).countWord.trans before.2.2.2.2.1
  have corePC : core.pc = base + 784#64 := by
    rw [show core.pc = _ from effect.1, readyPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have link : core.reg 1#5 = base + 704#64 := by
    rw [show core.reg 1#5 = _ from effect.2.1, readyPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  exact ⟨prepare, call, corePC, link, effect.2.2.1.trans readySP,
    effect.2.2.2.1.trans (before.2.2.1.trans context),
    effect.2.2.2.2.1.trans (before.2.2.2.1.trans buffer),
    effect.2.2.2.2.2.1.trans (congrArg (· + 104#64) readySP), count⟩


set_option maxRecDepth 16384 in
theorem ordinaryLastDispatch_borrowed {base : Addr} (c : Invocation base) :
    BorrowedPhase c.memory.scope.protected c.view (lastEntry (lengthEntry c)) := by
  obtain ⟨_, prior⟩ := ordinaryLengthWritten_borrowed c
  have sealed : sealedLength (lengthEntry c) = writeEncodedLength (lengthEntry c) := by
    unfold sealedLength endianStart encodeDone encodeStart writeEncodedLength
      Crypto.SHA512OneShot.RISCV64.reverseStart Crypto.SHA512OneShot.RISCV64.lengthStart
    rw [← lengthSetupCore_effect]
  let path := sealed.symm ▸ prior
  let gate := ordinaryLastDispatch c
  have args := borrowedSegment_observed gate.buffers passBuffersCheck.1 passBuffersCheck.2 passBuffersBound
    (c.scoped.preserved path.permissions)
  have start := path.append args
  obtain ⟨_, call⟩ := BorrowedPhase.fromSeed (shortCall_borrowed _ gate.call)
    (c.scoped.preserved start.permissions)
  exact ⟨_, start.append call⟩

end Crypto.SHA512Blocks.RISCV64.Caller
