import Proofs.SHA512Blocks.RISCV64CompressionResult
import Proofs.SHA512Blocks.MemoryEncoding
import Proofs.SHA512OneShot.RISCV64MessageCodec

namespace Crypto.SHA512Blocks.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Reference.SHA512Block (Block roundConstant)
open Crypto.Reference.SHA512Blocks (readBlocks readBlocks_length readState sha512Blocks)
open Crypto.SHA512Block.RISCV64 (inputHash messageWord wordOffset)
open Crypto.SHA512OneShot.RISCV64 (LoopOperands LoopInputs sourceAt blockWords deriveLoopInputs)

def argumentBlocks (args : Arguments) :=
  readBlocks args.data.toArray args.count.toNat

private theorem length_args (args : Arguments) :
    (argumentBlocks args).length = args.count.toNat :=
  readBlocks_length _ _

private theorem blocksFit (args : Arguments) : (argumentBlocks args).length < 2 ^ 64 := by
  rw [length_args]
  exact args.count.isLt

structure Operands (s : CPU) (args : Arguments) : Prop where
  hashApart : ∀ j < 64, outsideFrame s (s.reg 10#5 + BitVec.ofNat 64 j)
  tableApart : ∀ j < 640, outsideFrame s (s.pc + 1544#64 + BitVec.ofNat 64 j)
  tableHash : ∀ j < 640, 64 ≤ (s.pc + 1544#64 + BitVec.ofNat 64 j - s.reg 10#5).toNat
  constants : ∀ i : Fin 80, s.mem.read64 (s.pc + 1544#64 + wordOffset i.val) = roundConstant i
  dataApart : ∀ j < 128 * args.count.toNat, outsideFrame s (s.reg 11#5 + BitVec.ofNat 64 j)
  dataHash : ∀ j < 128 * args.count.toNat, 64 ≤ (s.reg 11#5 + BitVec.ofNat 64 j - s.reg 10#5).toNat
  countApart : ∀ j < 8, outsideFrame s (s.reg 12#5 + BitVec.ofNat 64 j)
  count : s.mem.read64 (s.reg 12#5) = args.count
  state : ∀ i : Fin 64, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) = args.state[i].toBitVec
  data : ∀ i : Fin (128 * args.count.toNat),
    s.mem.read8 (s.reg 11#5 + BitVec.ofNat 64 i.val) = args.data[i].toBitVec

theorem admitted_count {s : CPU} {args : Arguments} (a : Operands s args) :
    (gated s).reg 12#5 = BitVec.ofNat 64 (argumentBlocks args).length := by
  rw [gated_value s a.countApart, a.count, length_args, BitVec.ofNat_toNat]
  simp only [BitVec.setWidth_eq]

private theorem admitted_loopOperands {s : CPU} {args : Arguments} (a : Operands s args)
    (active : args.count ≠ 0#64) : LoopOperands (gated s) (argumentBlocks args) := by
  have activeCount : (counted s).reg 12#5 ≠ 0#64 := by
    rw [counted_value s a.countApart, a.count]
    exact active
  have table := gated_constantsAt s activeCount
  have input (i : Nat) : sourceAt (gated s) i = s.reg 11#5 + BitVec.ofNat 64 (128 * i) := by
    unfold sourceAt
    rw [gated_register _ _ (by decide) (by decide)]
  refine ⟨admitted_count a, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j bound
    rw [afterGate_hash, afterGate_stack]
    exact (by decide : 640 ≤ 752).trans (a.hashApart j bound)
  · intro j bound
    rw [table, afterGate_stack]
    exact (by decide : 640 ≤ 752).trans (a.tableApart j bound)
  · intro j bound
    rw [table, afterGate_hash]
    exact a.tableHash j bound
  · intro i
    rw [table, ← a.constants i]
    apply gated_read64
    intro j bound
    rw [BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add]
    exact a.tableApart _ (by have := i.isLt; omega)
  · intro i j bound
    have hi : i.val < args.count.toNat := by simpa only [length_args] using i.isLt
    rw [input, afterGate_stack, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (by decide : 640 ≤ 752).trans (a.dataApart _ (by omega))
  · intro i j bound
    have hi : i.val < args.count.toNat := by simpa only [length_args] using i.isLt
    rw [input, afterGate_hash, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact a.dataHash _ (by omega)
  · intro i j
    have hi : i.val < args.count.toNat := by simpa only [length_args] using i.isLt
    have block : (argumentBlocks args).get i = Crypto.Reference.SHA512Digest.blockAt args.data.toArray (128 * i.val) := by
      simp [argumentBlocks, readBlocks, List.get_eq_getElem]
    rw [block, input]
    apply blockWords
    · simpa using show 128 * i.val + 128 ≤ 128 * args.count.toNat by omega
    · intro k within
      let index : Fin (128 * args.count.toNat) := ⟨128 * i.val + k, by omega⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, gated_read8 _ _ (a.dataApart index.val index.isLt),
        a.data index, UInt8.ofBitVec_toBitVec]
      symm
      exact getElem!_pos args.data.toArray index.val (by simpa using index.isLt)

theorem admitted_inputs {s : CPU} {args : Arguments} (a : Operands s args) :
    LoopInputs (argumentBlocks args) (gated s) := by
  by_cases nonzero : args.count = 0#64
  · have empty : argumentBlocks args = [] := by
      apply List.length_eq_zero_iff.mp
      simp [length_args, nonzero]
    rw [empty]
    trivial
  · exact deriveLoopInputs _ _ (admitted_loopOperands a nonzero) (blocksFit args)

theorem admitted_initial {s : CPU} {args : Arguments} (a : Operands s args) :
    inputHash (gated s) = readState args.state := by
  apply Crypto.Reference.SHA512Digest.stateWords_injective
  apply Vector.ext
  intro i bound
  let index : Fin 8 := ⟨i, bound⟩
  change (inputHash (gated s)).words.get index = (readState args.state).words.get index
  rw [hashWord, afterGate_hash, state_read64 _ _ args.state a.state index]
  apply gated_read64
  intro j within
  rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact a.hashApart _ (by have := index.isLt; omega)

theorem returned_reference {s : CPU} {args : Arguments} (a : Operands s args) (i : Fin 8) :
    (returned s args.count.toNat).reg 10#5 = 0#64 ∧
      (returned s args.count.toNat).mem.read64 (s.reg 10#5 + wordOffset i.val) =
        (sha512Blocks (readState args.state) args.data.toArray args.count.toNat).2.words.get i := by
  refine ⟨returned_status _ _, ?_⟩
  have result := runCompressor_digest s (argumentBlocks args) (blocksFit args) (admitted_inputs a) (admitted_count a) i
  rw [admitted_initial a, length_args] at result
  exact result

end Crypto.SHA512Blocks.RISCV64
