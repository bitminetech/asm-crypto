import Proofs.SHA512OneShot.RISCV64MessageInput

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.Reference.SHA512Block (Block State compress)
open Crypto.SHA512Block.RISCV64 (seedUpdateCheckBlocks inputHash outsideFrame wordOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

def fullGate (s : CPU) := execute seedUpdateCheckBlocks s
def fullCall (s : CPU) := execute updateFullCall (fullGate s)

/-- The zero-full-block path joins the actual call continuation before the tail setup. -/
def runUpdateBlocks (n : Nat) (s : CPU) :=
  if n = 0 then fullGate s else runCompressor n (fullCall s)

private theorem blockCount_nonzero (n : Nat) (fit : n < 2 ^ 64) (hasBlock : n ≠ 0) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro zero
  have identity := congrArg BitVec.toNat zero
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at identity
  exact hasBlock identity

structure UpdateBlocksResult (s out : CPU) (n : Nat) : Prop where
  resume : out.pc = s.pc + 20#64
  stream : out.reg 9#5 = s.reg 9#5 + BitVec.ofNat 64 (128 * n)
  context : out.reg 8#5 = s.reg 8#5
  length : out.reg 18#5 = s.reg 18#5
  stack : out.reg 2#5 = s.reg 2#5

set_option maxRecDepth 8192 in
theorem runUpdateBlocks_control (s : CPU) (blocks : List Block)
    (count : s.reg 18#5 >>> 7 = BitVec.ofNat 64 blocks.length)
    (ready : blocks ≠ [] → CompressorInput (fullCall s) blocks) :
    UpdateBlocksResult s (runUpdateBlocks blocks.length s) blocks.length := by
  have gate := fullBlockGate_effect s
  by_cases hasBlock : blocks = []
  · subst blocks
    unfold runUpdateBlocks
    simp only [List.length_nil, if_true]
    refine ⟨?_, ?_, gate.context, gate.length, gate.stack⟩
    · have zero : s.reg 18#5 >>> 7 = 0#64 := count
      exact gate.cursor.trans (by rw [if_pos zero])
    · simpa using gate.source
  · have prepared := ready hasBlock
    have inputs := compressorOperands (fullCall s) blocks prepared
    have nonzero := blockCount_nonzero blocks.length prepared.fit (fun zero => hasBlock (List.length_eq_zero_iff.mp zero))
    unfold runUpdateBlocks
    rw [if_neg (fun zero => hasBlock (List.length_eq_zero_iff.mp zero))]
    have setup := updateFullCall_effect (fullGate s)
    have gatePC : (fullGate s).pc = s.pc + 6#64 := by
      rw [show (fullGate s).pc = _ from gate.cursor, if_neg (count ▸ nonzero)]
    have restored := runCompressor_stack _ _ prepared.fit inputs
    have returns := runCompressor_returns _ _ prepared.fit inputs prepared.hashDisjoint prepared.returnEven
    have preserve (i : Fin 13) := runCompressor_saved (fullCall s) blocks prepared.fit inputs prepared.hashDisjoint i
    have calledCount : (fullGate s).reg 12#5 = BitVec.ofNat 64 blocks.length := gate.count.trans count
    have stride : ((fullGate s).reg 12#5 <<< 7) = BitVec.ofNat 64 (128 * blocks.length) := by
      rw [calledCount]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt prepared.fit,
        Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mul_comm]
    refine ⟨?_, ?_, ?_, ?_, restored.trans (setup.stack.trans gate.stack)⟩
    · rw [returns, show (fullCall s).reg 1#5 = _ from setup.link, gatePC, BitVec.add_assoc]
      rfl
    · have reg9 : (runCompressor blocks.length (fullCall s)).reg 9#5 = (fullCall s).reg 9#5 := preserve 2
      rw [reg9, show (fullCall s).reg 9#5 = _ from setup.nextSource, stride, show (fullGate s).reg 9#5 = _ from gate.source]
    · exact (preserve 1).trans (setup.context.trans gate.context)
    · exact (preserve 3).trans (setup.length.trans gate.length)

set_option maxRecDepth 8192 in
theorem runUpdateBlocks_outside (s : CPU) (blocks : List Block)
    (ready : blocks ≠ [] → CompressorInput (fullCall s) blocks)
    (p : Addr) (frame : blocks ≠ [] → outsideFrame (fullCall s) p)
    (digest : 64 ≤ (p - s.reg 8#5).toNat) :
    (runUpdateBlocks blocks.length s).mem.cells p = s.mem.cells p := by
  have gate := fullBlockGate_effect s
  by_cases empty : blocks = []
  · subst blocks
    simp only [runUpdateBlocks, List.length_nil, if_true, fullGate, gate.memory]
  · have nonzero : blocks.length ≠ 0 := fun zero => empty (List.length_eq_zero_iff.mp zero)
    rw [runUpdateBlocks, if_neg nonzero]
    have prepared := ready empty
    have setup := updateFullCall_effect (fullGate s)
    have ctx : (fullCall s).reg 10#5 = s.reg 8#5 := setup.hash.trans gate.context
    have origin : (fullCall s).mem = s.mem := setup.memory.trans gate.memory
    rw [runCompressor_outside _ _ prepared.fit (compressorOperands _ _ prepared) p (frame empty)
      (by rw [ctx]; exact digest), origin]

def contextHash (s : CPU) (p : Addr) : State := inputHash (s.put 10#5 p)

theorem hashWord (s : CPU) (i : Fin 8) :
    (inputHash s).words.get i = s.mem.read64 (s.reg 10#5 + wordOffset i.val) := by
  fin_cases i <;> simp [inputHash, Crypto.Reference.SHA512Block.State.words, wordOffset] <;> rfl

theorem contextHash_word (s : CPU) (p : Addr) (i : Fin 8) :
    (contextHash s p).words.get i = s.mem.read64 (p + wordOffset i.val) := by
  rw [contextHash, hashWord]
  rw [Crypto.RISCV64.reg_put]
  rfl

set_option maxRecDepth 8192 in
theorem runUpdateBlocks_digest (s : CPU) (blocks : List Block)
    (ready : blocks ≠ [] → CompressorInput (fullCall s) blocks) (i : Fin 8) :
    (runUpdateBlocks blocks.length s).mem.read64 (s.reg 8#5 + wordOffset i.val) =
      (blocks.foldl (fun state block => compress block state) (contextHash s (s.reg 8#5))).words.get i := by
  have gate := fullBlockGate_effect s
  by_cases empty : blocks = []
  · subst blocks
    simp only [runUpdateBlocks, List.length_nil, if_true, fullGate, gate.memory, List.foldl_nil,
      contextHash_word]
  · have nonzero : blocks.length ≠ 0 := fun zero => empty (List.length_eq_zero_iff.mp zero)
    rw [runUpdateBlocks, if_neg nonzero]
    have prepared := ready empty
    have setup := updateFullCall_effect (fullGate s)
    have ctx : (fullCall s).reg 10#5 = s.reg 8#5 := setup.hash.trans gate.context
    have origin : (fullCall s).mem = s.mem := setup.memory.trans gate.memory
    have hash : inputHash (fullCall s) = contextHash s (s.reg 8#5) := by
      apply Crypto.Reference.SHA512Digest.stateWords_injective
      apply Vector.ext
      intro n bound
      change (inputHash (fullCall s)).words.get ⟨n, bound⟩ = (contextHash s (s.reg 8#5)).words.get ⟨n, bound⟩
      rw [hashWord, contextHash_word, ctx, origin]
    have digest := runCompressor_reference (fullCall s) blocks prepared i
    rwa [ctx, hash] at digest

end Crypto.SHA512OneShot.RISCV64
