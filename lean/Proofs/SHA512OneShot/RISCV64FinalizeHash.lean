import Proofs.SHA512OneShot.RISCV64FinalizeDigest
import Proofs.SHA512OneShot.RISCV64UpdateBlocks

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Block (Block State compress)
open Crypto.Reference.SHA512Digest (stateWords_injective)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

private theorem beforeBufferOffset (base : Addr) (i j : Fin 8) (off : Nat)
    (range : off = 72 ∨ off = 184) :
    112 ≤ (base + wordOffset i.val + BitVec.ofNat 64 j.val - (base + BitVec.ofNat 64 off)).toNat := by
  have canceled : base + wordOffset i.val + BitVec.ofNat 64 j.val - (base + BitVec.ofNat 64 off) =
      wordOffset i.val + BitVec.ofNat 64 j.val - BitVec.ofNat 64 off := by
    rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm base (wordOffset i.val + BitVec.ofNat 64 j.val),
      BitVec.add_sub_cancel]
  rw [canceled]
  rcases range with rfl | rfl
  · exact (show ∀ i j : Fin 8, 112 ≤ (wordOffset i.val + BitVec.ofNat 64 j.val - 72#64).toNat by decide +kernel) i j
  · exact (show ∀ i j : Fin 8, 112 ≤ (wordOffset i.val + BitVec.ofNat 64 j.val - 184#64).toNat by decide +kernel) i j

set_option maxRecDepth 8192 in
theorem prepFinalLength_hash (s : CPU) (count : BitVec 64)
    (value : s.mem.read64 (s.reg 8#5 + 64#64) = count)
    (buffer : s.reg 18#5 = s.reg 8#5 + 72#64) (block : Block)
    (first : 112 ≤ count.toNat % 128 → CompressorInput (padExtraEntry s) [block])
    (i : Fin 8) :
    (prepFinalLength s (count.toNat % 128)).mem.read64 (s.reg 8#5 + wordOffset i.val) =
      (if count.toNat % 128 < 112 then contextHash s (s.reg 8#5)
       else compress block (contextHash s (s.reg 8#5))).words.get i := by
  have branch := paddingDecision_effect s count value
  by_cases short : count.toNat % 128 < 112
  · rw [prepFinalLength, if_pos short, if_pos short, contextHash_word]
    exact congrArg (fun m => m.read64 (s.reg 8#5 + wordOffset i.val)) branch.memory
  · rw [prepFinalLength, if_neg short, if_neg short]
    have input := first (Nat.le_of_not_gt short)
    let entry := padExtraEntry s
    let result := padExtraReturn s
    have called := extraBlockCall_effect (padDecision s)
    have restored := runCompressor_one entry block input
    have ctx : entry.reg 10#5 = s.reg 8#5 := called.hash.trans branch.context
    have atBuffer : result.reg 18#5 = s.reg 8#5 + 72#64 := by
      have save : result.reg 18#5 = entry.reg 18#5 := restored.saved 3
      exact save.trans (called.buffer.trans (branch.buffer.trans buffer))
    have original : entry.mem = s.mem := called.memory.trans branch.memory
    have hash : inputHash entry = contextHash s (s.reg 8#5) := by
      apply stateWords_injective
      apply Vector.ext
      intro index bound
      let k : Fin 8 := ⟨index, bound⟩
      change (inputHash entry).words.get k = (contextHash s (s.reg 8#5)).words.get k
      rw [hashWord, ctx, original, contextHash_word]
    have noChange : (clearPrefix (execute clearSetup result) 14).mem.read64
        (s.reg 8#5 + wordOffset i.val) = result.mem.read64 (s.reg 8#5 + wordOffset i.val) := by
      apply read64_eq_of_cells
      intro j
      rw [(clearSecondBlock result).2]
      apply writeWords_outside
      rw [atBuffer]
      exact beforeBufferOffset _ i j 72 (Or.inl rfl)
    have digest := restored.digest i
    rw [ctx, hash] at digest
    exact noChange.trans digest

set_option maxRecDepth 8192 in
theorem digestCall_hash (s : CPU) (count : BitVec 64)
    (value : s.mem.read64 (s.reg 8#5 + 64#64) = count) (buffer : s.reg 18#5 = s.reg 8#5 + 72#64) :
    inputHash (digestCall s) = contextHash s (s.reg 8#5) := by
  let lengthWritten := writeEncodedLength s
  let entry := digestCall s
  have stored := writeEncodedLength_result s count value
  have call := enterSeedCompressor_effect lengthWritten
  have atHash : entry.reg 10#5 = s.reg 8#5 := call.context.trans (stored.regs _ (Or.inl rfl))
  apply stateWords_injective
  apply Vector.ext
  intro index bound
  let i : Fin 8 := ⟨index, bound⟩
  change (inputHash entry).words.get i = (contextHash s (s.reg 8#5)).words.get i
  rw [hashWord, atHash, show entry.mem = lengthWritten.mem from call.memory, contextHash_word]
  apply read64_eq_of_cells
  intro j
  apply stored.outside
  have position : s.reg 18#5 + 112#64 = s.reg 8#5 + 184#64 := by
    rw [buffer, BitVec.add_assoc]
    rfl
  rw [position]
  exact (by decide : 16 ≤ 112).trans (beforeBufferOffset _ i j 184 (Or.inr rfl))

end Crypto.SHA512OneShot.RISCV64
