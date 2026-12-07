import Proofs.SHA512Blocks.RISCV64OrdinarySelectedState

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Access Width Instruction)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText BorrowedPhase forwardEven)
open Crypto.SHA512CallerRebindImage.RISCV64 (final)
open Crypto.Keccak256 (byteLength)

theorem passBuffers_effect (s : CPU) :
    let out := execute passBuffersCode s
    out.pc = s.pc + 6#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = s.reg 8#5 ∧
      out.reg 11#5 = s.reg 18#5 ∧ out.reg 12#5 = 1#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [passBuffersCode, execute, Crypto.SHA512Block.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.advance,
    CPU.put, CPU.reg, BitVec.add_assoc]

private theorem extraDispatch_data (s : CPU) :
    dataEvents extraDispatchCode s = [.write (s.reg 2#5 + 104#64) .double] := by
  simp (config := {decide := true}) [dataEvents, extraDispatchCode, storeCount, pointCount, countDispatch,
    Crypto.SHA512Block.RISCV64.scalar, Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.reg]

theorem extraDispatch_effect (s : CPU) :
    let ready := execute extraDispatchCode s
    ready.pc = s.pc + 220#64 ∧ ready.reg 1#5 = s.pc + 8#64 ∧ ready.reg 2#5 = s.reg 2#5 ∧
      ready.reg 10#5 = s.reg 10#5 ∧ ready.reg 11#5 = s.reg 11#5 ∧ ready.reg 12#5 = s.reg 2#5 + 104#64 ∧
      ready.mem = s.mem.write64 (s.reg 2#5 + 104#64) (s.reg 12#5) := by
  simp (config := {decide := true}) [extraDispatchCode, storeCount, pointCount, countDispatch, execute,
    Crypto.SHA512Block.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.advance, CPU.put, CPU.write, CPU.reg,
    Crypto.RISCV64.Width.store, BitVec.add_assoc]

structure ExtraDispatch {base : Addr} (c : Invocation base) where
  buffers : SegmentAccess extraBuffersImage passBuffersCode (chosenState c) (extraBuffers (chosenState c))
  call : SegmentAccess extraDispatchImage extraDispatchCode (extraBuffers (chosenState c)) (extraEntry (chosenState c))
  pc : (extraEntry (chosenState c)).pc = base + 784#64
  link : (extraEntry (chosenState c)).reg 1#5 = base + 572#64
  stack : (extraEntry (chosenState c)).reg 2#5 = c.view.reg 2#5 - 432#64
  state : (extraEntry (chosenState c)).reg 10#5 = c.view.reg 2#5 - 320#64
  input : (extraEntry (chosenState c)).reg 11#5 = c.view.reg 2#5 - 320#64 + 72#64
  count : (extraEntry (chosenState c)).reg 12#5 = c.view.reg 2#5 - 432#64 + 104#64
  one : (extraEntry (chosenState c)).mem.read64 ((extraEntry (chosenState c)).reg 12#5) = 1#64

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
noncomputable def ordinaryExtraDispatch {base : Addr} (c : Invocation base)
    (long : 112 ≤ c.message.bytes.size % 128) : ExtraDispatch c := by
  let s := chosenState c
  let ready := extraBuffers s
  let core := extraEntry s
  have view := ordinarySelectedView c
  have pc : s.pc = base + 464#64 + 94#64 := by
    rw [view.pc, if_neg (Nat.not_lt.mpr long)]
  have even : s.pc.toNat % 2 = 0 := by
    rw [pc, BitVec.add_assoc]
    exact forwardEven base 558 (by have := c.caller.imageAligned; omega) (by decide)
  have entrance := c.codeSlice final 464 (byteLength final + 2) (by decide +kernel) (by decide +kernel)
    (by omega) c.caller.code.finalCode
  have existsText : Nonempty (CallerText final (base + 464#64) (byteLength final + 2) s) := by
    obtain ⟨_, path⟩ := ordinarySelected_borrowed c
    exact ⟨entrance.native path⟩
  let text := Classical.choice existsText
  have split : final.take 33 ++ extraBuffersImage ++ final.drop 36 = final := by decide +kernel
  have plain : dataEvents passBuffersCode s = [] := rfl
  have prepare : SegmentAccess extraBuffersImage passBuffersCode s ready :=
    segmentFromLoadedText (base + 464#64) (final.take 33) extraBuffersImage (final.drop 36) passBuffersCode
      pc even (by rw [split]; exact text.loaded) (byteLength final + 2) text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (by rw [plain]; simp) (by rw [plain]; simp)
  have before := passBuffers_effect s
  have updated := text.segment prepare (by decide +kernel) rfl
  have readyPC : ready.pc = base + 464#64 + 100#64 := by
    rw [show ready.pc = _ from before.1, pc, BitVec.add_assoc]
    rfl
  have readyEven : ready.pc.toNat % 2 = 0 := by
    rw [show ready.pc = _ from before.1]
    exact forwardEven s.pc 6 even (by decide)
  have readySP : ready.reg 2#5 = c.view.reg 2#5 - 432#64 := before.2.1.trans view.stack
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
  obtain ⟨_, native⟩ := ordinarySelected_borrowed c
  have grants (access : Access) (seen : access ∈ dataEvents extraDispatchCode ready) :
      access.permitted ready.mem = true ∧ RAMWindow access.span.1 access.span.2 := by
    rw [extraDispatch_data, List.mem_singleton] at seen
    subst access
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨aligned, ?_⟩, ?_⟩
    · rw [slotAt, show ready.mem = s.mem from before.2.2.2.2.2]
      apply (allPerm_true_iff _ _ _ _).mpr
      intro j good
      rw [native.permissions]
      exact (allPerm_true_iff _ _ _ _).mp write j good
    · simpa only [Access.span, Width.bytes, slotAt] using ram
  have splitCall : final.take 36 ++ extraDispatchImage ++ final.drop 39 = final := by decide +kernel
  have call : SegmentAccess extraDispatchImage extraDispatchCode ready core :=
    segmentFromLoadedText (base + 464#64) (final.take 36) extraDispatchImage (final.drop 39) extraDispatchCode
      readyPC readyEven (by rw [splitCall]; exact updated.loaded) (byteLength final + 2) updated.ram updated.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun e h => (grants e h).1) (fun e h => (grants e h).2)
  have effect := extraDispatch_effect ready
  have count : core.mem.read64 (core.reg 12#5) = 1#64 :=
    (countCall_effect ready 216#64).countWord.trans before.2.2.2.2.1
  have corePC : core.pc = base + 784#64 := by
    rw [show core.pc = _ from effect.1, readyPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have link : core.reg 1#5 = base + 572#64 := by
    rw [show core.reg 1#5 = _ from effect.2.1, readyPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  exact ⟨prepare, call, corePC, link, effect.2.2.1.trans readySP,
    effect.2.2.2.1.trans (before.2.2.1.trans view.context),
    effect.2.2.2.2.1.trans (before.2.2.2.1.trans view.buffer),
    effect.2.2.2.2.2.1.trans (congrArg (· + 104#64) readySP), count⟩

set_option maxRecDepth 16384 in
theorem ordinaryExtraDispatch_borrowed {base : Addr} (c : Invocation base)
    (long : 112 ≤ c.message.bytes.size % 128) :
    BorrowedPhase c.memory.scope.protected c.view (extraEntry (chosenState c)) := by
  obtain ⟨head, chosen⟩ := ordinarySelected_borrowed c
  let gate := ordinaryExtraDispatch c long
  obtain ⟨tail, call⟩ := BorrowedPhase.fromSeed (extraDispatch_borrowed gate.buffers gate.call)
    (c.scoped.preserved chosen.permissions)
  exact ⟨head ++ tail, chosen.append call⟩

end Crypto.SHA512Blocks.RISCV64.Caller
