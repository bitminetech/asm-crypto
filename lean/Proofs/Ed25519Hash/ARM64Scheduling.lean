import Proofs.Ed25519Hash.ARM64Platform

namespace Crypto.Ed25519.Hash.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Mul.ARM64 (code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFpSqrt.ARM64.Restricted (restrictMem restricted_scope restricted_read8 restricted_read64)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI final)
open Crypto.HMACSHA256 (EncodedByteList regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions savedRegister)
open Crypto.SHA512Final.ARM64 (FramedSchedule)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)

def hashScope {profile : LinkProfile} {base : Word} (c : ClosingCall profile base) : BorrowScope where
  shared p := (prefixRegion c.cpu c.words).Contains p ∨ (countRegion c.cpu).Contains p ∨
    (⟨c.cpu.readReg64 .x2, c.extent⟩ : Region).Contains p ∨
    (⟨base, (linkedProgram profile base).code.length⟩ : Region).Contains p ∨
    (shaRegion profile base).Contains p
  exclusive p := (openingFrame c.cpu).Contains p ∨ (⟨c.cpu.readReg64 .x3, 64⟩ : Region).Contains p

private noncomputable def boundedCPU {profile : LinkProfile} {base : Word} (c : ClosingCall profile base) :=
  c.cpu.setMem (restrictMem (hashScope c) c.cpu.mem)

private theorem sha_code_view {profile : LinkProfile} {base : Word} (c : ClosingCall profile base)
    (prog : Program) (off : Nat) (start : prog.base = (shaRegion profile base).base + BitVec.ofNat 64 off)
    (fits : off + prog.code.length ≤ 2352) (loaded : prog.CodeLoaded c.cpu.mem) :
    prog.CodeLoaded (boundedCPU c).mem := by
  apply code_view loaded
  intro i hi
  refine .inl (.inr (.inr (.inr (.inr ?_))))
  rw [start, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset (shaRegion profile base) c.initLink.valid _ (by change off + i < 2352; omega)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
private noncomputable def boundedCall {profile : LinkProfile} {base : Word} (c : ClosingCall profile base) :
    ClosingCall profile base := by
  let s := boundedCPU c
  let mem := c.cpu.mem
  have bounds := c.opening
  let borrow := hashScope c
  have openMem : OpeningMemory s c.words :=
    ⟨bounds.length, bounds.space, bounds.aligned, (restricted_read64 borrow mem _).trans bounds.lengthWord,
      bounds.prefixValid, bounds.countValid, bounds.prefixFrame, bounds.countFrame,
      fun p h => restrict_byte_read (.inl (.inr (.inl h))) (bounds.countRead p h),
      fun p h => restrict_byte_read (.inl (.inl h)) (bounds.prefixRead p h),
      fun p h => restrict_byte_write (.inl h) (bounds.frameWrite p h)⟩
  have initMem : InitLinkMemory profile base s := by
    refine ⟨c.initLink.valid, c.initLink.separate, c.initLink.baseAligned, ?_,
      fun i => (restricted_read8 borrow mem _).trans (c.initLink.ivBytes i), ?_⟩
    · intro p h
      have inside := regionSlice_inside _ _ _ c.initLink.valid (by decide : 2280 + 64 ≤ 2352) p h
      exact restrict_byte_read (.inl (.inr (.inr (.inr (.inr inside))))) (c.initLink.readIV p h)
    · apply sha_code_view c _ 112 rfl _ c.initLink.initCode
      change 112 + (Crypto.SHA512.ARM64.initImage 0#64).code.length ≤ 2352
      decide +kernel
  have updateMem : UpdateLinkMemory profile base s := by
    refine ⟨c.update.valid, fun p h => restrict_byte_read (.inl (.inr (.inr (.inr (.inr h))))) (c.update.readable p h),
      ?_, ?_, (restricted_read64 borrow mem _).trans c.update.single,
      fun i => (restricted_read64 borrow mem _).trans (c.update.table i)⟩
    · apply sha_code_view c _ 160 rfl _ c.update.update
      change 160 + (Crypto.SHA512Update.ARM64.program 0#64).code.length ≤ 2352
      decide +kernel
    · apply sha_code_view c _ 704 _ _ c.update.blocks
      · change base + shaBaseOffset profile + 160#64 + 544#64 = base + shaBaseOffset profile + 704#64
        rw [BitVec.add_assoc (base + shaBaseOffset profile)]
        rfl
      · change 704 + (Crypto.SHA512Block.ARM64.blockProgram 0#64).code.length ≤ 2352
        decide +kernel
  have wrapper : (linkedProgram profile base).CodeLoaded s.mem := by
    apply code_view c.code
    intro i hi
    refine .inl (.inr (.inr (.inr (.inl ?_))))
    have inside := (codeLoaded_iff.mp c.code).2.1
    change (⟨base, (linkedProgram profile base).code.length⟩ : Region).Contains (base + BitVec.ofNat 64 i)
    exact caller_region_contains_offset ⟨base, (linkedProgram profile base).code.length⟩ inside i hi
  have data : EncodedByteList s.mem (s.readReg64 .x2) c.message :=
    ⟨(restricted_read64 borrow mem _).trans c.messageValue.size,
      (restricted_read64 borrow mem _).trans c.messageValue.offset,
      (restricted_read64 borrow mem _).trans c.messageValue.count,
      fun i => (restricted_read8 borrow mem _).trans (c.messageValue.bytes i)⟩
  refine ⟨⟨s, c.words, c.prefixBytes, c.message, c.extent, c.pc, c.live, wrapper, openMem, initMem,
    updateMem, c.prefixWidth, fun i => (restricted_read8 borrow mem _).trans (c.prefixValue i),
    fun p h => restrict_byte_read (.inr (.inl h)) (c.frameRead p h),
    c.messageValid, c.extentFits, c.messageAligned, c.messageLayout, c.messageSize, data,
    fun p h => restrict_byte_read (.inl (.inr (.inr (.inl h)))) (c.messageRead p h), c.messageFrame, c.fit⟩,
    ?_, c.digestValid, c.digestFrame, c.digestImage, fun p h => restrict_byte_write (.inr h) (c.digestWrite p h)⟩
  apply sha_code_view c _ 464 rfl _ c.finalCode
  change 464 + (final 0#64).code.length ≤ 2352
  decide +kernel

private theorem finished_abi {profile : LinkProfile} {base : Word} {c : ClosingCall profile base} {out events}
    (r : Finished c out events) : OrdinaryABI c.cpu out := by
  refine ⟨r.stack, r.returns, ?_, r.status, r.running⟩
  intro i
  by_cases low : i.val < 4
  · have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      have values : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases values with h | h | h | h
      · exact .inl (Fin.ext h)
      · exact .inr (.inl (Fin.ext h))
      · exact .inr (.inr (.inl (Fin.ext h)))
      · exact .inr (.inr (.inr (Fin.ext h)))
    rcases cases with rfl | rfl | rfl | rfl
    · exact r.fp
    · exact r.link
    · exact r.x19
    · exact r.x20
  · exact r.unspilled i (by omega)

structure ScheduledResult {profile : LinkProfile} {base : Word} (c : ClosingCall profile base) (out : State) : Prop where
  abi : OrdinaryABI c.cpu out
  vectors : out.vregs = c.cpu.vregs
  fpsr : out.fpsr = c.cpu.fpsr
  threadPointer : out.tpidrEl0 = c.cpu.tpidrEl0
  x18 : out.readReg64 .x18 = c.cpu.readReg64 .x18
  digest : ∀ i : Fin 64, out.mem.read8 (c.cpu.readReg64 .x3 + BitVec.ofNat 64 i.val) =
    ((Crypto.Reference.Ed25519HashRFC.reference c.prefixBytes c.message.bytes).2.get i).toBitVec
  shared : ∀ p, (hashScope c).shared p → ¬(hashScope c).exclusive p → out.mem.cells p = c.cpu.mem.cells p

structure HashSeparated {profile base} (c : ClosingCall profile base) : Prop where
  outputPrefix : (⟨c.cpu.readReg64 .x3, 64⟩ : Region).Disjoint (prefixRegion c.cpu c.words)
  outputLength : (⟨c.cpu.readReg64 .x3, 64⟩ : Region).Disjoint (countRegion c.cpu)
  outputMessage : (⟨c.cpu.readReg64 .x3, 64⟩ : Region).Disjoint ⟨c.cpu.readReg64 .x2, c.extent⟩
  outputCode : (⟨c.cpu.readReg64 .x3, 64⟩ : Region).Disjoint ⟨base, (linkedProgram profile base).code.length⟩
  stackCode : (openingFrame c.cpu).Disjoint ⟨base, (linkedProgram profile base).code.length⟩

theorem HashSeparated.disjoint {profile base} {c : ClosingCall profile base} (h : HashSeparated c)
    (p : Word) : (hashScope c).shared p → ¬(hashScope c).exclusive p := by
  intro shared exclusive
  rcases exclusive with frame | dest
  · rcases shared with pref | length | message | wrapper | sha
    · exact c.opening.prefixFrame p ⟨frame, pref⟩
    · exact c.opening.countFrame p ⟨frame, length⟩
    · exact c.messageFrame p ⟨frame, message⟩
    · exact h.stackCode p ⟨frame, wrapper⟩
    · exact c.initLink.separate p ⟨frame, sha⟩
  · rcases shared with pref | length | message | wrapper | sha
    · exact h.outputPrefix p ⟨dest, pref⟩
    · exact h.outputLength p ⟨dest, length⟩
    · exact h.outputMessage p ⟨dest, message⟩
    · exact h.outputCode p ⟨dest, wrapper⟩
    · exact c.digestImage p ⟨dest, sha⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
private theorem transferHash {profile base} (c : ClosingCall profile base)
    (env : BorrowEnvironment (hashScope c) (fun _ => True)) {serial events}
    (run : Finished (boundedCall c) serial events) :
    ∃ out, (∀ fpcr, FramedSchedule env 0 ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
      ScheduledResult c out ∧ ∀ e ∈ events, CallAccess (hashScope c) (observedAccessEvent e) := by
  let view := boundedCall c
  have mask := restricted_scope (hashScope c) c.cpu.mem
  have rights : ScopedPermissions (hashScope c) view.cpu.mem := ⟨mask.read, mask.exec, mask.write⟩
  obtain ⟨out, actual, registers, cells, abi, preserved⟩ := Crypto.SHA512Update.ARM64.native_restricted_schedule
    run.replay rights env 0 c.cpu rfl (fun _ _ => rfl) (finished_abi run)
  have platform := linked_platform run.replay
  refine ⟨out, actual, ⟨abi, ?_, ?_, ?_, (projected_x18 registers).symm.trans run.x18, ?_, preserved⟩, run.replay.borrowed_accesses rights⟩
  · have same := congrArg State.vregs registers
    exact same.symm.trans platform.vectors
  · have same := congrArg State.fpsr registers
    exact same.symm.trans platform.fpsr
  · have same := congrArg State.tpidrEl0 registers
    exact same.symm.trans platform.thread
  · intro i
    let region : Region := ⟨c.cpu.readReg64 .x3, 64⟩
    let p := c.cpu.readReg64 .x3 + BitVec.ofNat 64 i.val
    have inside : region.Contains p := caller_region_contains_offset region c.digestValid i.val i.isLt
    exact (read8_of_cell p (cells p (.inr inside))).symm.trans (run.digest i)

theorem scheduledHash {profile : LinkProfile} {base : Word} (c : ClosingCall profile base)
    (env : BorrowEnvironment (hashScope c) (fun _ => True)) :
    ∃ out events, (∀ fpcr, FramedSchedule env 0 ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
      events.length ≤ 18000 * c.message.bytes.size + 1221171 ∧ ScheduledResult c out ∧
      ∀ e ∈ events, CallAccess (hashScope c) (observedAccessEvent e) := by
  obtain ⟨_, events, proof⟩ := finishHash (boundedCall c)
  obtain ⟨out, actual, result, access⟩ := transferHash c env proof
  exact ⟨out, events, actual, proof.work, result, access⟩

set_option maxRecDepth 14000 in
theorem scheduledHash_matched {profile base} (a b : ClosingCall profile base) (pub : HashPublic a b)
    (envA : BorrowEnvironment (hashScope a) (fun _ => True))
    (envB : BorrowEnvironment (hashScope b) (fun _ => True)) :
    ∃ outA outB events,
      (∀ fpcr, FramedSchedule envA 0 ⟨a.cpu, fpcr⟩ events ⟨outA, fpcr⟩) ∧
      (∀ fpcr, FramedSchedule envB 0 ⟨b.cpu, fpcr⟩ events ⟨outB, fpcr⟩) ∧
      events.length ≤ 18000 * a.message.bytes.size + 1221171 ∧
      ScheduledResult a outA ∧ ScheduledResult b outB ∧
      (∀ e ∈ events, CallAccess (hashScope a) (observedAccessEvent e)) ∧
      (∀ e ∈ events, CallAccess (hashScope b) (observedAccessEvent e)) := by
  have agreement : HashPublic (boundedCall a) (boundedCall b) :=
    ⟨⟨pub.stream.stack, pub.stream.prefixPtr, pub.stream.lengthPtr, pub.stream.descriptor,
      pub.stream.words, pub.stream.offset, pub.stream.count⟩, pub.digest, pub.link⟩
  obtain ⟨_, _, events, left, right⟩ := finishHash_matched (boundedCall a) (boundedCall b) agreement
  obtain ⟨outA, runA, aResult, aAccess⟩ := transferHash a envA left
  obtain ⟨outB, runB, bResult, bAccess⟩ := transferHash b envB right
  exact ⟨outA, outB, events, runA, runB, left.work, aResult, bResult, aAccess, bAccess⟩

end Crypto.Ed25519.Hash.ARM64
