import Proofs.Ed25519FePow.ARM64LoopStep

namespace Crypto.Ed25519.FePow.ARM64

open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)

structure LoopCursor (base : Word) (initial : Arm64.State) (n : Nat) : Prop where
  path : LinkedPath initial (powerLoop base initial n)
  pc : (powerLoop base initial n).pc = base + (if n = 255 then 128#64 else 72#64)
  live : (powerLoop base initial n).status = .Running
  stack : (powerLoop base initial n).sp = initial.sp
  exponent : (powerLoop base initial n).readReg64 .x21 = initial.readReg64 .x21
  destination : (powerLoop base initial n).readReg64 .x19 = initial.readReg64 .x19
  counter : (powerLoop base initial n).readReg64 .x20 =
    (if n = 255 then (-1#64) else BitVec.ofNat 64 (254 - n))
  keepsCell : ∀ p, 32 ≤ (p - (initial.sp + 32#64)).toNat → 64 ≤ (p - (initial.sp - 64#64)).toNat →
    (powerLoop base initial n).mem.cells p = initial.mem.cells p

private theorem next_position (n : Fin 255) :
    (if 254 - n.val = 0 then 128#64 else 72#64) = (if n.val + 1 = 255 then 128#64 else 72#64) := by
  have last : 254 - n.val = 0 ↔ n.val + 1 = 255 := by have := n.isLt; omega
  by_cases done : n.val + 1 = 255
  · rw [if_pos done, if_pos (last.mpr done)]
  · rw [if_neg done, if_neg (fun h => done (last.mp h))]

private theorem next_counter : ∀ n : Fin 255, BitVec.ofNat 64 (254 - n.val) - 1#64 =
    (if n.val + 1 = 255 then -1#64 else BitVec.ofNat 64 (254 - (n.val + 1))) := by decide +kernel

private theorem advance_cursor {base initial n} (current : LoopCursor base initial n)
    (bound : n < 255) (next : RoundRun base (powerLoop base initial n) ⟨254 - n, by omega⟩ e) :
    LoopCursor base initial (n + 1) := by
  refine ⟨current.path.trans next.path, ?_, next.placement.awake,
    next.stack.trans current.stack, next.exponent.trans current.exponent,
    next.destination.trans current.destination, ?_, ?_⟩
  · exact next.pc.trans (congrArg (fun offset : Word => base + offset) (next_position ⟨n, bound⟩))
  · exact next.counter.trans (next_counter ⟨n, bound⟩)
  · intro p acc work
    have accNext : 32 ≤ (p - ((powerLoop base initial n).sp + 32#64)).toNat := by rw [current.stack]; exact acc
    have workNext : 64 ≤ (p - ((powerLoop base initial n).sp - 64#64)).toNat := by rw [current.stack]; exact work
    exact (round_keeps_cell next.placement accNext workNext).trans (current.keepsCell p acc work)

private theorem round_from_cursor {base : Word} {initial : Arm64.State} {e n : Nat}
    (start : LoopStart base initial) (table : ExponentTable (initial.readReg64 .x21) e initial)
    (apart : TableApart (initial.readReg64 .x21) initial.sp)
    (current : LoopCursor base initial n) (bound : n < 255) :
    RoundRun base (powerLoop base initial n) ⟨254 - n, by omega⟩ e := by
  obtain ⟨_, prior⟩ := current.path
  have startNext : LoopStart base (powerLoop base initial n) := by
    refine ⟨?_, current.live, prior.keepsCode start.wrapper, prior.keepsCode start.multiplier,
      start.slots.transport current.path current.stack⟩
    simpa only [if_neg (show n ≠ 255 by omega)] using current.pc
  have count : (powerLoop base initial n).readReg64 .x20 = BitVec.ofNat 64 (254 - n) := by
    simpa only [if_neg (show n ≠ 255 by omega)] using current.counter
  have gap : TableApart (initial.readReg64 .x21) (powerLoop base initial n).sp := by
    rw [current.stack]
    exact apart
  have cells (j : Fin 32) := current.keepsCell _ (apart j).1 (apart j).2
  exact run_round startNext count current.exponent (table.transport current.path cells) gap

theorem loop_cursor {base : Word} {initial : Arm64.State} {e : Nat}
    (start : LoopStart base initial) (index : initial.readReg64 .x20 = 254#64)
    (table : ExponentTable (initial.readReg64 .x21) e initial)
    (apart : TableApart (initial.readReg64 .x21) initial.sp) :
    ∀ n ≤ 255, LoopCursor base initial n := by
  intro n bound
  induction n with
  | zero =>
    exact ⟨⟨[], .nil _ start.live⟩, start.pc, start.live, rfl, rfl, rfl, index, fun _ _ _ => rfl⟩
  | succ n ih =>
    have current := ih (by omega)
    have more : n < 255 := by omega
    exact advance_cursor current more (round_from_cursor start table apart current more)

theorem loop_placements {base : Word} {initial : Arm64.State} {e : Nat}
    (start : LoopStart base initial) (index : initial.readReg64 .x20 = 254#64)
    (table : ExponentTable (initial.readReg64 .x21) e initial)
    (apart : TableApart (initial.readReg64 .x21) initial.sp) :
    ∀ (n : Nat) (bound : n < 255), PowerRoundPlacement base (powerLoop base initial n) ⟨254 - n, by omega⟩ e := by
  intro n bound
  have prior := loop_cursor start index table apart n (by omega)
  exact (round_from_cursor start table apart prior bound).placement

end Crypto.Ed25519.FePow.ARM64
