import Proofs.SHA512OneShot.RISCV64BlockLoopOperands

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.Reference.SHA512Block (Block)
open Crypto.SHA512Block.RISCV64

structure LoopProgress (s out : CPU) (n : Nat) : Prop where
  stack : out.reg 2#5 = s.reg 2#5
  context : out.reg 10#5 = s.reg 10#5
  source : out.reg 11#5 = s.reg 11#5 + BitVec.ofNat 64 (128 * n)
  count : out.reg 12#5 = 0#64
  exit : n ≠ 0 → out.pc = s.pc + 0x588#64
  outside : ∀ p : Addr, 640 ≤ (p - s.reg 2#5).toNat → 64 ≤ (p - s.reg 10#5).toNat →
    out.mem.cells p = s.mem.cells p

private structure LoopStepProgress (s mid : CPU) (n : Nat) : Prop where
  stack : mid.reg 2#5 = s.reg 2#5
  context : mid.reg 10#5 = s.reg 10#5
  source : mid.reg 11#5 = s.reg 11#5 + 128#64
  count : mid.reg 12#5 = BitVec.ofNat 64 n
  cursor : mid.pc = s.pc + (if n = 0 then 0x588#64 else 0#64)
  outside : ∀ p : Addr, 640 ≤ (p - s.reg 2#5).toNat → 64 ≤ (p - s.reg 10#5).toNat →
    mid.mem.cells p = s.mem.cells p

set_option maxRecDepth 8192 in
private theorem checkedLoopStep (s : CPU) (block : Block) (n : Nat)
    (first : CoreInput (execute blockSetup s) block)
    (fit : n < 2^64) (count : s.reg 12#5 = BitVec.ofNat 64 (n+1)) :
    LoopStepProgress s (runBlock s) n := by
  let setup := execute blockSetup s
  let mid := runBlock s
  have enters := blockSetup_effect s
  have stack : setup.reg 2#5 = s.reg 2#5 := enters.2.2.2.2 _ (by decide) (by decide)
  have hash : setup.reg 10#5 = s.reg 10#5 := enters.2.2.2.2 _ (by decide) (by decide)
  have ptr : setup.reg 11#5 = s.reg 11#5 := enters.2.2.2.2 _ (by decide) (by decide)
  have expected : setup.reg 12#5 = BitVec.ofNat 64 (n+1) :=
    (enters.2.2.2.2 _ (by decide) (by decide)).trans count
  have step := blockLatch_effect setup block first n fit expected
  have source : mid.reg 11#5 = s.reg 11#5 + 128#64 :=
    (blockLatch_messageCursor setup block first n fit expected).trans (congrArg (· + 128#64) ptr)
  refine ⟨step.2.2.2.1.trans stack, step.2.2.2.2.trans hash, source, step.2.2.1, ?_, ?_⟩
  · rw [show mid.pc = _ from step.1, show setup.pc = _ from enters.2.2.1]
    split <;> simp [BitVec.add_assoc]
  · intro p scratch digest
    have kept := blockCore_outside setup block first p (by rw [stack]; exact scratch) (by rw [hash]; exact digest)
    have midMemory : mid.mem = (blockCore setup).mem := step.2.1
    have setupMemory : setup.mem = s.mem := enters.2.2.2.1
    rw [midMemory, kept, setupMemory]

private theorem concatProgress {s mid out : CPU} {n : Nat} (first : LoopStepProgress s mid n)
    (last : LoopProgress mid out n) (empty : n = 0 → out = mid) :
    LoopProgress s out (n + 1) := by
  refine ⟨last.stack.trans first.stack, last.context.trans first.context, ?_, last.count, ?_, ?_⟩
  · rw [last.source, first.source, BitVec.add_assoc,
      ← show BitVec.ofNat 64 128 = 128#64 from rfl, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm 128]
  · intro _
    by_cases endOfInput : n = 0
    · rw [empty endOfInput, first.cursor, if_pos endOfInput]
    · rw [last.exit endOfInput, first.cursor, if_neg endOfInput, BitVec.add_zero]
  · intro p scratch digest
    exact (last.outside p (by rw [first.stack]; exact scratch) (by rw [first.context]; exact digest)).trans
      (first.outside p scratch digest)

private theorem stepInputs (block : Block) (rest : List Block) (s : CPU) :
    LoopInputs (block :: rest) s ↔ CoreInput (execute blockSetup s) block ∧ LoopInputs rest (runBlock s) := Iff.rfl

attribute [local irreducible] runBlock LoopInputs

set_option maxRecDepth 8192 in
theorem runBlocks_progress (blocks : List Block) (s : CPU) (ready : LoopInputs blocks s)
    (fit : blocks.length < 2 ^ 64) (count : s.reg 12#5 = BitVec.ofNat 64 blocks.length) :
    LoopProgress s (runBlocks blocks.length s) blocks.length := by
  induction blocks generalizing s with
  | nil =>
    rw [List.length_nil, runBlocks_zero]
    exact ⟨rfl, rfl, by simp, count, fun impossible => False.elim (impossible rfl), fun _ _ _ => rfl⟩
  | cons block rest ih =>
    obtain ⟨first, tail⟩ := (stepInputs block rest s).mp ready
    have left : rest.length < 2^64 := Nat.lt_of_succ_lt fit
    have mid := checkedLoopStep s block rest.length first left count
    have after := ih (runBlock s) tail left mid.count
    rw [List.length_cons, runBlocks_succ]
    exact concatProgress mid after (fun h => h.symm ▸ runBlocks_zero (runBlock s))

end Crypto.SHA512OneShot.RISCV64
