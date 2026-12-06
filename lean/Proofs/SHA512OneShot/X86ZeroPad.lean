import Proofs.SHA512Block.X86SeedZeroPrefix

namespace Crypto.SHA512OneShot.X86_64

open Crypto.SHA512Block.X86_64 (zeroPrefix zeroTested zeroIteration zeroIteration_effect zeroTest_effect)

open X86
open Crypto.ARM64.Imported (address_delta)

def zeroFinished (s : Cpu) (first : Nat) := zeroTested (zeroPrefix s (128 - first))

structure ZeroInput (s : Cpu) (first : Nat) : Prop where
  start : s.regs.get .rcx = BitVec.ofNat 64 first
  live : s.ms = none
  head : canonical s.rip = true
  tail : canonical (s.rip + 19#64) = true

structure ZeroView (s out : Cpu) (first n : Nat) : Prop where
  index : out.regs.get .rcx = BitVec.ofNat 64 (first + n)
  buffer : out.regs.get .r12 = s.regs.get .r12
  stack : out.regs.get .rsp = s.regs.get .rsp
  pc : out.rip = s.rip
  live : out.ms = none
  zero : ∀ i, first ≤ i → i < first + n → out.mem.read (s.regs.get .r12 + BitVec.ofNat 64 i) = 0#8
  preserved : ∀ p, (p - s.regs.get .r12).toNat < first ∨ first + n ≤ (p - s.regs.get .r12).toNat →
    out.mem.read p = s.mem.read p

private theorem delta (base : Val) (off : Nat) (bound : off ≤ 128) :
    (base + BitVec.ofNat 64 off - base).toNat = off := by
  rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem zeroPrefix_effect (s : Cpu) (first : Nat) (input : ZeroInput s first) (n : Nat) (limit : first + n ≤ 128) :
    ZeroView s (zeroPrefix s n) first n := by
  induction n with
  | zero =>
    exact ⟨input.start, rfl, rfl, rfl, input.live, fun i a b => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    let before := zeroPrefix s n
    let next := zeroIteration before
    have prev := ih (by omega)
    have small : (before.regs.get .rcx).toNat < 128 := by
      rw [show before.regs.get .rcx = _ from prev.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have step := zeroIteration_effect before prev.live small
      (by rw [show before.rip = _ from prev.pc]; exact input.head)
      (by rw [show before.rip = _ from prev.pc]; exact input.tail)
    have address : before.regs.get .r12 + before.regs.get .rcx = s.regs.get .r12 + BitVec.ofNat 64 (first+n) :=
      congrArg₂ (· + ·) prev.buffer prev.index
    have store : next.mem = before.mem.write (s.regs.get .r12 + BitVec.ofNat 64 (first+n)) 0#8 := by
      rw [show next.mem = _ from step.memory, address]
    change ZeroView s next first (n+1)
    refine ⟨?_, step.buffer.trans prev.buffer, step.stack.trans prev.stack, step.pc.trans prev.pc, step.live, ?_, ?_⟩
    · rw [step.count, prev.index, ← BitVec.ofNat_add, Nat.add_assoc]
    · intro i lower within
      by_cases last : i = first+n
      · rw [last, store, Mem.read_write_same]
      · have away : s.regs.get .r12 + BitVec.ofNat 64 i ≠ s.regs.get .r12 + BitVec.ofNat 64 (first+n) := by
          intro e
          have eq := congrArg (fun p => (p - s.regs.get .r12).toNat) e
          dsimp only at eq
          rw [delta _ i (by omega), delta _ (first+n) (by omega)] at eq
          exact last eq
        rw [store, Mem.read_write_ne _ _ _ _ away, prev.zero i lower (by omega)]
    · intro p outside
      have away : p ≠ s.regs.get .r12 + BitVec.ofNat 64 (first+n) := by
        intro same
        rw [same, delta _ (first+n) (by omega)] at outside
        omega
      rw [store, Mem.read_write_ne _ _ _ _ away, prev.preserved p (by omega)]

theorem zeroFinished_effect (s : Cpu) (first : Nat) (input : ZeroInput s first) (fit : first ≤ 128) :
    (zeroFinished s first).rip = s.rip + 19#64 ∧
    (∀ i, first ≤ i → i < 128 → (zeroFinished s first).mem.read (s.regs.get .r12 + BitVec.ofNat 64 i) = 0#8) ∧
    (∀ p, (p - s.regs.get .r12).toNat < first ∨ 128 ≤ (p - s.regs.get .r12).toNat →
      (zeroFinished s first).mem.read p = s.mem.read p) := by
  let before := zeroPrefix s (128 - first)
  have prev := zeroPrefix_effect s first input (128 - first) (by omega)
  have test := zeroTest_effect before prev.live (by rw [show before.rip = _ from prev.pc]; exact input.tail)
  have bound : ¬ (before.regs.get .rcx).toNat < 128 := by
    rw [show before.regs.get .rcx = _ from prev.index, show first + (128 - first) = 128 by omega]
    decide
  refine ⟨?_, ?_, ?_⟩
  · rw [show (zeroFinished s first).rip = _ from test.pc, show before.rip = _ from prev.pc, if_neg bound]
  · intro i start finish
    rw [show (zeroFinished s first).mem = _ from test.memory]
    exact prev.zero i start (by omega)
  · intro p outside
    rw [show (zeroFinished s first).mem = _ from test.memory]
    apply prev.preserved p
    rw [show first + (128 - first) = 128 by omega]
    exact outside

end Crypto.SHA512OneShot.X86_64
