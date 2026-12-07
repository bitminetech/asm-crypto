import Proofs.SHA512Final.RISCV64Selection
import Proofs.SHA512Blocks.RISCV64OrdinaryExtraDispatch

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width Instruction)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText BorrowedPhase forwardEven)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Blocks.RISCV64.Caller
open Crypto.SHA512CallerRebindImage.RISCV64 (final)
open Crypto.Keccak256 (byteLength)

structure DispatchEntry (base : Addr) (s : CPU) (input : Input) : Prop
    extends Geometry base s input where
  countWrite : s.mem.canWrite (s.reg 2#5 - 112#64 + 104#64) 8 = true
  countSlot : RAMWindow (s.reg 2#5 - 112#64 + 104#64) 8

structure ExtraDispatch (base : Addr) (s : CPU) (input : Input) where
  buffers : SegmentAccess extraBuffersImage passBuffersCode (chosen s input) (extraBuffers (chosen s input))
  call : SegmentAccess extraDispatchImage extraDispatchCode (extraBuffers (chosen s input)) (extraEntry (chosen s input))
  site : BlocksSite base s (extraEntry (chosen s input))
  link : (extraEntry (chosen s input)).reg 1#5 = base + 108#64
  one : (extraEntry (chosen s input)).mem.read64 ((extraEntry (chosen s input)).reg 12#5) = 1#64

private theorem dispatch_accesses (s : CPU) :
    dataEvents extraDispatchCode s = [.write (s.reg 2#5 + 104#64) .double] := by
  simp (config := {decide := true}) [dataEvents, extraDispatchCode, storeCount, pointCount, countDispatch,
    Crypto.SHA512Block.RISCV64.scalar, Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.reg]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
noncomputable def extra_dispatch {base root input} (entry : DispatchEntry base root input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope root.mem) (long : 112 ≤ input.count.toNat % 128) :
    ExtraDispatch base root input := by
  let s := chosen root input
  let ready := extraBuffers s
  let core := extraEntry s
  have view := selection_view entry.toPaddingEntry
  have pc : s.pc = base + 94#64 := view.pc.trans (congrArg (base + ·) (if_neg (Nat.not_lt_of_ge long)))
  have even : s.pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven base 94 entry.aligned (by decide)
  obtain ⟨_, native⟩ := selection_replays entry.toPaddingEntry scope permissions
  let text := (Classical.choice entry.text).native native
  have split : final.take 33 ++ extraBuffersImage ++ final.drop 36 = final := by decide +kernel
  have plain : dataEvents passBuffersCode s = [] := rfl
  have prepare : SegmentAccess extraBuffersImage passBuffersCode s ready :=
    segmentFromLoadedText base (final.take 33) extraBuffersImage (final.drop 36) passBuffersCode
      pc even (by rw [split]; exact text.loaded) (byteLength final + 2) text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (by rw [plain]; simp) (by rw [plain]; simp)
  have before := passBuffers_effect s
  have updated := text.segment prepare (by decide +kernel) rfl
  have readyPC : ready.pc = base + 100#64 := by
    rw [show ready.pc = _ from before.1, pc, BitVec.add_assoc]
    rfl
  have readyEven : ready.pc.toNat % 2 = 0 := by
    rw [show ready.pc = _ from before.1]
    exact forwardEven s.pc 6 even (by decide)
  have readySP : ready.reg 2#5 = root.reg 2#5 - 112#64 := before.2.1.trans view.stack
  have slot : ready.reg 2#5 + 104#64 = root.reg 2#5 - 112#64 + 104#64 := congrArg (· + 104#64) readySP
  have aligned : (ready.reg 2#5 + 104#64).toNat % 8 = 0 := by
    rw [slot, BitVec.toNat_add, BitVec.toNat_sub]
    have initial := entry.stackAligned
    change (((2^64 - 112 + (root.reg 2#5).toNat) % 2^64 + 104) % 2^64) % 8 = 0
    omega
  have grants (access : Access) (seen : access ∈ dataEvents extraDispatchCode ready) :
      access.permitted ready.mem = true ∧ RAMWindow access.span.1 access.span.2 := by
    rw [dispatch_accesses, List.mem_singleton] at seen
    subst access
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨aligned, ?_⟩, ?_⟩
    · rw [slot, show ready.mem = s.mem from before.2.2.2.2.2]
      apply (allPerm_true_iff _ _ _ _).mpr
      intro j good
      rw [native.permissions]
      exact (allPerm_true_iff _ _ _ _).mp entry.countWrite j good
    · simpa only [Access.span, Width.bytes, slot] using entry.countSlot
  have splitCall : final.take 36 ++ extraDispatchImage ++ final.drop 39 = final := by decide +kernel
  have call : SegmentAccess extraDispatchImage extraDispatchCode ready core :=
    segmentFromLoadedText base (final.take 36) extraDispatchImage (final.drop 39) extraDispatchCode
      readyPC readyEven (by rw [splitCall]; exact updated.loaded) (byteLength final + 2) updated.ram updated.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun e h => (grants e h).1) (fun e h => (grants e h).2)
  have effect := extraDispatch_effect ready
  have count : core.mem.read64 (core.reg 12#5) = 1#64 :=
    (countCall_effect ready 216#64).countWord.trans before.2.2.2.2.1
  have corePC : core.pc = base + 320#64 := by
    rw [show core.pc = _ from effect.1, readyPC, BitVec.add_assoc]
    rfl
  have link : core.reg 1#5 = base + 108#64 := by
    rw [show core.reg 1#5 = _ from effect.2.1, readyPC, BitVec.add_assoc]
    rfl
  exact ⟨prepare, call, ⟨corePC, effect.2.2.1.trans readySP,
    effect.2.2.2.1.trans (before.2.2.1.trans view.context),
    effect.2.2.2.2.1.trans (before.2.2.2.1.trans view.buffer),
    effect.2.2.2.2.2.1.trans slot⟩, link, count⟩

end Crypto.SHA512Final.RISCV64
