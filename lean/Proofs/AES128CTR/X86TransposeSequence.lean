import Proofs.AES128CTR.X86Transpose

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

private theorem run_append (a b : List Instr) (s : Cpu) : execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

def bitSequenceCode (n : Nat) : List Instr := ((List.finRange 8).take n).flatMap transposeWordCode

theorem bit_sequence_next (n : Nat) (fits : n < 8) :
    bitSequenceCode (n + 1) = bitSequenceCode n ++ transposeWordCode ⟨n, fits⟩ := by
  have inside : n < (List.finRange 8).length := by simpa using fits
  simp only [bitSequenceCode, List.take_succ_eq_append_getElem inside, List.flatMap_append,
    List.flatMap_singleton, List.getElem_finRange]
  rfl

set_option maxRecDepth 8192 in
theorem bit_sequence_effect (s : Cpu) (base : Val) (n : Nat) (fits : n ≤ 8) (live : s.ms = none)
    (position : s.rip = base + BitVec.ofNat 64 (bitsliceOffset + 0x174))
    (masks : ∀ j : Fin 3, s.mem.readSize .q (base + BitVec.ofNat 64 (bitMaskOffset j)) = swapMask j) :
    let out := execute (bitSequenceCode n) s
    (∀ i : Fin 8, transposeWords out i = if i.val < n then transposeBits (transposeWords s i) else transposeWords s i) ∧
    (∀ r, r ≠ .rax → (∀ i : Fin 8, r ≠ transposeRegister i) → out.regs.get r = s.regs.get r) ∧
    out.mem = s.mem ∧ out.rip = s.rip + BitVec.ofNat 64 (81 * n) ∧ out.ms = none := by
  induction n with
  | zero => simp [bitSequenceCode, execute, live]
  | succ n ih =>
    let i : Fin 8 := ⟨n, by omega⟩
    let prior := execute (bitSequenceCode n) s
    let out := execute (transposeWordCode i) prior
    obtain ⟨words, regs, mem, pc, status⟩ := ih (by omega)
    have atWord : prior.rip = base + BitVec.ofNat 64 (bitsliceOffset + bitSwapOffset i 0) := by
      rw [pc, position, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      simp only [bitSwapOffset, i, Fin.val_zero, Nat.mul_zero, Nat.add_zero, Nat.add_assoc]
    have literals (j : Fin 3) : prior.mem.readSize .q (base + BitVec.ofNat 64 (bitMaskOffset j)) = swapMask j := by
      rw [mem]
      exact masks j
    obtain ⟨value, kept, memory, nextPC, running⟩ := transpose_word_effect prior base i status atWord literals
    dsimp only
    rw [bit_sequence_next n (by omega), run_append]
    refine ⟨?_, fun r temp outside => (kept r temp (outside i)).trans (regs r temp outside), memory.trans mem, ?_, running⟩
    · intro j
      change transposeWords out j = _
      by_cases current : j = i
      · subst j
        rw [if_pos (by change n < n + 1; omega)]
        have old : transposeWords prior i = transposeWords s i := by
          simpa only [show ¬i.val < n by simp [i], if_false] using words i
        exact value.trans (congrArg transposeBits old)
      · have injective : ∀ a b : Fin 8, transposeRegister a = transposeRegister b → a = b := by decide +kernel
        have notTemp : ∀ a : Fin 8, transposeRegister a ≠ .rax := by decide +kernel
        have stable : transposeWords out j = transposeWords prior j :=
          kept _ (notTemp j) (fun eq => current (injective _ _ eq))
        have same : (j.val < n + 1) = (j.val < n) := propext (by
          have neq : j.val ≠ n := fun eq => current (Fin.ext eq)
          omega)
        rw [stable, words]
        simp only [same]
    · change out.rip = _
      rw [nextPC, pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

def byteSequenceCode (inverse : Bool) (n : Nat) : List Instr :=
  ((List.finRange 12).take n).flatMap (byteMoveCode inverse)

theorem byte_sequence_next (inverse : Bool) (n : Nat) (fits : n < 12) :
    byteSequenceCode inverse (n + 1) = byteSequenceCode inverse n ++ byteMoveCode inverse ⟨n, fits⟩ := by
  have inside : n < (List.finRange 12).length := by simpa using fits
  simp only [byteSequenceCode, List.take_succ_eq_append_getElem inside, List.flatMap_append,
    List.flatMap_singleton, List.getElem_finRange]
  rfl

set_option maxRecDepth 8192 in
theorem byte_sequence_effect (s : Cpu) (base : Val) (inverse : Bool) (n : Nat) (fits : n ≤ 12) (live : s.ms = none)
    (position : s.rip = base + BitVec.ofNat 64 (bitsliceOffset + (if inverse then 0x30 else 0x405)))
    (masks : ∀ j : Fin 12, s.mem.readSize .q (base + BitVec.ofNat 64 (byteMaskOffset j)) = (byteSwapAt j).mask) :
    let out := execute (byteSequenceCode inverse n) s
    transposeWords out = (byteSwaps.take n).foldl (fun words swap => swap.transform words) (transposeWords s) ∧
    (∀ r, r ≠ .rax → (∀ i : Fin 8, r ≠ transposeRegister i) → out.regs.get r = s.regs.get r) ∧
    out.mem = s.mem ∧ out.rip = s.rip + BitVec.ofNat 64 (27 * n) ∧ out.ms = none := by
  induction n with
  | zero => simp [byteSequenceCode, execute, live]
  | succ n ih =>
    let i : Fin 12 := ⟨n, by omega⟩
    let prior := execute (byteSequenceCode inverse n) s
    let out := execute (byteMoveCode inverse i) prior
    obtain ⟨words, regs, mem, pc, status⟩ := ih (by omega)
    have atSwap : prior.rip = base + BitVec.ofNat 64 (bitsliceOffset + byteMoveOffset inverse i) := by
      rw [pc, position, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      simp only [byteMoveOffset, i, Nat.add_assoc]
    have mask : prior.mem.readSize .q (base + BitVec.ofNat 64 (byteMaskOffset i)) = (byteSwapAt i).mask := by
      rw [mem]
      exact masks i
    obtain ⟨value, frame, memory, nextPC, running⟩ := byte_swap_effect prior base inverse i status atSwap mask
    have swaps : byteSwaps.take (n + 1) = byteSwaps.take n ++ [byteSwapAt i] :=
      List.take_succ_eq_append_getElem (by change n < 12; omega)
    dsimp only
    rw [byte_sequence_next inverse n (by omega), run_append]
    refine ⟨?_, fun r temp outside => (frame r temp outside).trans (regs r temp outside), memory.trans mem, ?_, running⟩
    · change transposeWords out = _
      rw [value, words, swaps, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · change out.rip = _
      rw [nextPC, pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.AES128CTR.X86_64
