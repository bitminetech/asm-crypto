import Proofs.Ed25519PublicKey.RISCV64PointFrameGeometry
import Proofs.Ed25519PublicKey.RISCV64PointReturnABI

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.Poly1305.RISCV64 (reservedStack savedBase)
open Crypto.SHA512Block.RISCV64 (wordOffset)

set_option maxRecDepth 8192 in
private theorem reboundMulComputedGeometry (s : CPU)
    (snapshot : SnapshotDisjoint (mulEntryPointers s) 12#5 256)
    (destination : s.reg 10#5 = (pointMulEntry s).reg 2#5 + 560#64)
    (rounds : ∀ i < 256, PointMulIterationGeometry (mulLoop (pointMulEntry s) i)) :
    let finish := mulComputed s
    finish.reg 2#5 = (pointMulEntry s).reg 2#5 ∧
      finish.reg 8#5 = (pointMulEntry s).reg 2#5 + BitVec.ofNat 64 560 := by
  have sp := mulLoop_stack (pointMulEntry s) 256 rounds
  have keep := mulLoop_keeps (pointMulEntry s) 8#5 (Or.inl rfl) 256 rounds
  exact ⟨sp, keep.trans ((pointMulEntry_initial s snapshot).destination.trans destination)⟩

set_option maxRecDepth 8192 in
theorem reboundMulOutputDisjoint (s : CPU)
    (snapshot : SnapshotDisjoint (mulEntryPointers s) 12#5 256)
    (destination : s.reg 10#5 = (pointMulEntry s).reg 2#5 + 560#64)
    (rounds : ∀ i < 256, PointMulIterationGeometry (mulLoop (pointMulEntry s) i)) :
    PointOutputDisjoint (mulComputed s) := by
  let finish := mulComputed s
  obtain ⟨sp, dest⟩ := reboundMulComputedGeometry s snapshot destination rounds
  refine ⟨?_⟩
  intro i j
  change 128 ≤ (finish.reg 2#5 + wordOffset i.val + BitVec.ofNat 64 j.val - finish.reg 8#5).toNat
  rw [sp, dest, wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact wrappedStackOffset ((pointMulEntry s).reg 2#5) (8 * i.val + j.val) 560 128
    (by have := i.isLt; have := j.isLt; omega) (by decide) (by decide)

private theorem computedFromStart (s : CPU) :
    mulComputed s = mulLoop (pointMulEntry s) 256 := rfl

private theorem copiedFromComputed (s : CPU) :
    mulCopied s = Crypto.Poly1305.RISCV64.execute (pointOutputCode 16) (mulComputed s) := rfl

attribute [local irreducible] mulComputed mulCopied mulLoop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem reboundMulCopied_keepsStackByte (s : CPU)
    (snapshot : SnapshotDisjoint (mulEntryPointers s) 12#5 256)
    (destination : s.reg 10#5 = (pointMulEntry s).reg 2#5 + 560#64)
    (rounds : ∀ i < 256, PointMulIterationGeometry (mulLoop (pointMulEntry s) i))
    (off : Nat) (lo : 256 ≤ off) (hi : off ≤ 1024) (outside : off < 560 ∨ 688 ≤ off) :
    let byte := (pointMulEntry s).reg 2#5 + BitVec.ofNat 64 off
    (mulCopied s).mem.cells byte = (pointMulEntry s).mem.cells byte := by
  let byte := (pointMulEntry s).reg 2#5 + BitVec.ofNat 64 off
  let finish := mulComputed s
  have geometry := reboundMulComputedGeometry s snapshot destination rounds
  have gap : 128 ≤ (byte - finish.reg 8#5).toNat := by
    rw [show finish.reg 8#5 = _ from geometry.2]
    rcases outside with before | after
    · exact wrappedStackOffset ((pointMulEntry s).reg 2#5) off 560 128 before (by decide) (by decide)
    · have h : byte = (pointMulEntry s).reg 2#5 + BitVec.ofNat 64 560 + BitVec.ofNat 64 (off - 560) := by
        simp only [byte, BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [Nat.add_sub_cancel' (by omega : 560 ≤ off)]
      rw [h, BitVec.add_comm ((pointMulEntry s).reg 2#5 + BitVec.ofNat 64 560), BitVec.add_sub_cancel,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  have output := pointOutput_effect finish (reboundMulOutputDisjoint s snapshot destination rounds) 16 (by decide)
  change (mulCopied s).mem.cells byte = (pointMulEntry s).mem.cells byte
  rw [copiedFromComputed, show (Crypto.Poly1305.RISCV64.execute (pointOutputCode 16) finish).mem = _ from output.memory,
    writeWords_outside _ _ _ _ _ gap]
  exact (congrArg (fun u : CPU => u.mem.cells byte) (computedFromStart s)).trans
    (mulLoop_protectsAbove (pointMulEntry s) 256 off (by omega) (by omega) rounds)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem reboundMulSavedReturn (s : CPU)
    (snapshot : SnapshotDisjoint (mulEntryPointers s) 12#5 256)
    (destination : s.reg 10#5 = (pointMulEntry s).reg 2#5 + 560#64)
    (rounds : ∀ i < 256, PointMulIterationGeometry (mulLoop (pointMulEntry s) i))
    (aligned : (s.reg 1#5).toNat % 2 = 0) :
    SavedCallerReturn s (mulCopied s) := by
  let call := s
  have entered := pointMulEntry_initial call snapshot
  have saved : savedBase call = (pointMulEntry s).reg 2#5 + BitVec.ofNat 64 384 := by
    rw [show (pointMulEntry call).reg 2#5 = _ from entered.stack,
      reservedStack, savedBase, show BitVec.ofNat 64 (384 + 112) = 112#64 + BitVec.ofNat 64 384 from rfl,
      ← BitVec.sub_sub, BitVec.sub_add_cancel]
  refine ⟨aligned, ?_⟩
  intro i
  let word := savedBase call + BitVec.ofNat 64 (8 * i.val)
  have kept : (mulCopied call).mem.read64 word = (pointMulEntry s).mem.read64 word := by
    apply read64_eq_of_cells
    intro j
    let off := 384 + 8 * i.val + j.val
    have lo : 384 ≤ off := by unfold off; omega
    have hi : off < 488 := by unfold off; have := i.isLt; have := j.isLt; omega
    have position : word + BitVec.ofNat 64 j.val = (pointMulEntry s).reg 2#5 + BitVec.ofNat 64 off := by
      simp only [word, saved, off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    rw [position]
    exact reboundMulCopied_keepsStackByte s snapshot destination rounds off (by omega) (by omega) (Or.inl (by omega))
  exact kept.trans (pointMulEntry_savedWord call snapshot i)

end Crypto.Ed25519.PublicKey.RISCV64
