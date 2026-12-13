import Proofs.ChaCha20.RISCV64XorFrame
import Proofs.ChaCha20.RISCV64XorIteration

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.ARM64.Imported (address_reconstruct read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (setPC)

def runChunks : Nat → CPU → CPU
  | 0, s => execute [inputGuard] s
  | fuel + 1, s => runChunks fuel (runIteration (execute [inputGuard] s))

structure StreamEntry (s : CPU) : Prop where
  nested : NestedEntry s
  sourceStable : ∀ i < remainingBytes s,
    96 ≤ (atByte (source s) i - frameBase s).toNat ∧ 64 ≤ (atByte (source s) i - s.reg 2#5).toNat ∧
    4 ≤ (atByte (source s) i - counterAddress s).toNat
  targetStable : ∀ i < remainingBytes s,
    96 ≤ (atByte (target s) i - frameBase s).toNat ∧ 64 ≤ (atByte (target s) i - s.reg 2#5).toNat ∧
    4 ≤ (atByte (target s) i - counterAddress s).toNat
  sourceTarget : ∀ i < remainingBytes s, ∀ j < remainingBytes s,
    atByte (source s) i ≠ atByte (target s) j
  keyTarget : ∀ i < 32, ∀ j < remainingBytes s, atByte (streamKey s) i ≠ atByte (target s) j
  nonceTarget : ∀ i < 12, ∀ j < remainingBytes s, atByte (streamNonce s) i ≠ atByte (target s) j

private theorem distance_of_disjoint (p base : Addr) (n : Nat) (apart : ∀ j < n, p ≠ atByte base j) :
    n ≤ (p - base).toNat := by
  by_contra! near
  exact apart _ near (address_reconstruct base p).symm

theorem copy_entry {s : CPU} (entry : StreamEntry s) : IterationEntry s := by
  have fit : chunkLength s ≤ remainingBytes s := Nat.min_le_right _ _
  refine ⟨entry.nested, ?_, ?_, fun i hi => entry.sourceStable i (hi.trans_le fit)⟩
  · intro i hi j hj
    exact entry.sourceTarget i (hi.trans_le fit) j (hj.trans_le fit)
  · intro i hi j hj e
    have fits := (entry.targetStable j (hj.trans_le fit)).2.1
    rw [← e, atByte_delta _ _ (by have : chunkLength s ≤ 64 := Nat.min_le_left _ _; omega)] at fits
    exact (Nat.not_lt_of_ge fits) (hi.trans_le (Nat.min_le_left _ _))

theorem advance {s t : CPU} (entry : StreamEntry s) (move : IterationResult s t)
    (aligned : t.pc.toNat % 2 = 0) : StreamEntry t := by
  have frame : frameBase t = frameBase s := congrArg (· - 96#64) move.stack
  have ctr : counterAddress t = counterAddress s := congrArg (· + counterSlot) move.stack
  have fit : chunkLength s ≤ remainingBytes s := Nat.min_le_right _ _
  refine ⟨⟨aligned, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [move.key, move.stack] using entry.nested.keyScratch
  · simpa only [move.nonce, move.stack] using entry.nested.nonceScratch
  · simpa only [move.key, frame] using entry.nested.keyFrame
  · simpa only [move.nonce, frame] using entry.nested.nonceFrame
  · simpa only [move.key, ctr] using entry.nested.keyCounter
  · simpa only [move.nonce, ctr] using entry.nested.nonceCounter
  · intro i hi
    rw [move.remaining] at hi
    rw [move.nextSource, move.stack, frame, ctr, atByte_add]
    exact entry.sourceStable _ (by omega)
  · intro i hi
    rw [move.remaining] at hi
    rw [move.nextTarget, move.stack, frame, ctr, atByte_add]
    exact entry.targetStable _ (by omega)
  · intro i hi j hj
    rw [move.remaining] at hi hj
    rw [move.nextSource, move.nextTarget, atByte_add, atByte_add]
    exact entry.sourceTarget _ (by omega) _ (by omega)
  · intro i hi j hj
    rw [move.remaining] at hj
    rw [move.key, move.nextTarget, atByte_add]
    exact entry.keyTarget i hi _ (by omega)
  · intro i hi j hj
    rw [move.remaining] at hj
    rw [move.nonce, move.nextTarget, atByte_add]
    exact entry.nonceTarget i hi _ (by omega)

private theorem aligned_add_four (pc : Addr) (aligned : pc.toNat % 2 = 0) :
    (pc + 4#64).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  change (pc.toNat + 4) % 2 = 0
  omega

private theorem advance_distance (a b : Addr) (n k : Nat) (within : k ≤ n)
    (away : n ≤ (a - b).toNat) : n - k ≤ (a - atByte b k).toNat := by
  have limit := (a - b).isLt
  have e : a - atByte b k = a - b - BitVec.ofNat 64 k := by
    simp only [atByte, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have sum : 2 ^ 64 - k + (a - b).toNat = (a - b).toNat - k + 2 ^ 64 := by omega
  rw [sum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem earlier_byte (addr : Addr) (n k i : Nat) (fit : n < 2 ^ 64)
    (within : k ≤ n) (earlier : i < k) : n - k ≤ (atByte addr i - atByte addr k).toNat := by
  have direction : atByte addr i - atByte addr k = BitVec.ofNat 64 i - BitVec.ofNat 64 k := by
    simp only [atByte, Crypto.ARM64.Imported.bv_add_sub_add_left]
  rw [direction, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem same_read {m t : Arm64.Memory} (base : Addr) (n : Nat)
    (same : ∀ i < n, t.cells (atByte base i) = m.cells (atByte base i)) :
    readBytes t base n = readBytes m base n := by
  apply Vector.ext
  intro i hi
  have cell := same i hi
  simp only [atByte] at cell
  simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, cell]

structure StreamResult (s out : CPU) : Prop where
  bytes : ∀ i, i < remainingBytes s →
    out.mem.read8 (atByte (target s) i) = s.mem.read8 (atByte (source s) i) ^^^
      ((Crypto.Reference.chacha20Block (readBytes s.mem (streamKey s) 32)
        (streamCounter s + UInt32.ofNat (i / 64)) (readBytes s.mem (streamNonce s) 12))[i % 64]'(by omega)).toBitVec
  stack : out.reg 2#5 = s.reg 2#5
  pc : out.pc = s.pc + 100#64
  exterior : ∀ a, 96 ≤ (a - frameBase s).toNat → 64 ≤ (a - s.reg 2#5).toNat →
    4 ≤ (a - counterAddress s).toNat → remainingBytes s ≤ (a - target s).toNat → out.mem.cells a = s.mem.cells a

attribute [local irreducible] execute runIteration

set_option maxHeartbeats 6500000 in
theorem stream_body (fuel : Nat) (s : CPU) (count : fuel = (remainingBytes s + 63) / 64)
    (entry : StreamEntry s) : StreamResult s (runChunks fuel s) := by
  induction fuel generalizing s with
  | zero =>
    have empty : remainingBytes s = 0 := by omega
    have zero : s.reg 22#5 = 0 := BitVec.eq_of_toNat_eq empty
    rw [runChunks, input_guard, if_pos zero]
    refine ⟨?_, rfl, rfl, fun _ _ _ _ _ => rfl⟩
    intro i hi
    omega
  | succ fuel ih =>
    have nonempty : remainingBytes s ≠ 0 := by omega
    have nz : s.reg 22#5 ≠ 0 := fun e => nonempty (congrArg BitVec.toNat e)
    let ready := setPC s (s.pc + 4#64)
    let next := runIteration ready
    have good : StreamEntry ready := by
      have ne := entry.nested
      exact ⟨⟨aligned_add_four _ ne.aligned, ne.keyScratch, ne.nonceScratch, ne.keyFrame, ne.nonceFrame, ne.keyCounter, ne.nonceCounter⟩,
        entry.sourceStable, entry.targetStable, entry.sourceTarget, entry.keyTarget, entry.nonceTarget⟩
    have head := iteration_effect ready (copy_entry good)
    have samePC : next.pc = s.pc := by
      rw [head.pc]
      exact BitVec.add_sub_cancel s.pc 4#64
    have left : remainingBytes next = remainingBytes s - chunkLength s := head.remaining
    have tailSize : fuel = (remainingBytes next + 63) / 64 := by rw [left, chunkLength]; omega
    have tail := ih next tailSize (advance good head (by rw [samePC]; exact entry.nested.aligned))
    have stack : next.reg 2#5 = s.reg 2#5 := head.stack
    have frame : frameBase next = frameBase s := congrArg (· - 96#64) stack
    have counterSlotAddr : counterAddress next = counterAddress s := congrArg (· + counterSlot) stack
    have src : source next = atByte (source s) (chunkLength s) := head.nextSource
    have dst : target next = atByte (target s) (chunkLength s) := head.nextTarget
    rw [runChunks, input_guard, if_neg nz]
    change StreamResult s (runChunks fuel next)
    refine ⟨?_, tail.stack.trans stack, tail.pc.trans (congrArg (· + 100#64) samePC), ?_⟩
    · intro i hi
      by_cases before : i < chunkLength s
      · have stable := entry.targetStable i hi
        have keep := tail.exterior (atByte (target s) i) (by rw [frame]; exact stable.1) (by rw [stack]; exact stable.2.1)
          (by rw [counterSlotAddr]; exact stable.2.2)
          (by rw [dst, left]; exact earlier_byte _ _ _ _ (s.reg 22#5).isLt (Nat.min_le_right _ _) before)
        rw [read8_of_cell _ keep]
        have within : i < 64 := before.trans_le (Nat.min_le_left _ _)
        simpa only [Nat.div_eq_of_lt within, Nat.mod_eq_of_lt within,
          show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero] using head.output i before
      · have full : chunkLength s = 64 := by unfold chunkLength at *; omega
        let j := i - 64
        have jfit : j < remainingBytes next := by rw [left, full]; omega
        have sum : 64 + j = i := by omega
        have blockIndex : j / 64 + 1 = i / 64 := by dsimp [j]; omega
        have offset : j % 64 = i % 64 := by dsimp [j]; omega
        have tailByte := tail.bytes j jfit
        have key : readBytes next.mem (streamKey next) 32 = readBytes s.mem (streamKey s) 32 := by
          rw [head.key]
          apply same_read
          intro k hk
          exact head.exterior _ (entry.nested.keyFrame k hk) (entry.nested.keyScratch k hk) (entry.nested.keyCounter k hk)
            (distance_of_disjoint _ _ _ fun a ha => entry.keyTarget k hk a (ha.trans_le (Nat.min_le_right _ _)))
        have nonce : readBytes next.mem (streamNonce next) 12 = readBytes s.mem (streamNonce s) 12 := by
          rw [head.nonce]
          apply same_read
          intro k hk
          exact head.exterior _ (entry.nested.nonceFrame k hk) (entry.nested.nonceScratch k hk) (entry.nested.nonceCounter k hk)
            (distance_of_disjoint _ _ _ fun a ha => entry.nonceTarget k hk a (ha.trans_le (Nat.min_le_right _ _)))
        have stable := entry.sourceStable i hi
        have keep := head.exterior (atByte (source s) i) stable.1 stable.2.1 stable.2.2
          (distance_of_disjoint _ _ _ fun a ha => entry.sourceTarget i hi a (ha.trans_le (Nat.min_le_right _ _)))
        have ctr : streamCounter next + UInt32.ofNat (j / 64) = streamCounter s + UInt32.ofNat (i / 64) := by
          rw [head.counter]
          change streamCounter s + 1 + UInt32.ofNat (j / 64) = _
          rw [← blockIndex, UInt32.ofNat_add, UInt32.add_assoc]
          exact congrArg (streamCounter s + ·) (UInt32.add_comm _ _)
        rw [src, dst, full, atByte_add, atByte_add, sum, read8_of_cell _ keep, key, nonce, ctr] at tailByte
        simpa only [offset] using tailByte
    · intro a aframe ascratch acounter atarget
      have moved : remainingBytes next ≤ (a - target next).toNat := by
        rw [left, dst]
        exact advance_distance _ _ _ _ (Nat.min_le_right _ _) atarget
      rw [tail.exterior a (by rwa [frame]) (by rwa [stack]) (by rwa [counterSlotAddr]) moved]
      exact head.exterior a aframe ascratch acounter ((Nat.min_le_right _ _).trans atarget)

end Crypto.ChaCha20.RISCV64
