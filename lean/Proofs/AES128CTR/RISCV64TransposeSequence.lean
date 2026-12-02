import Proofs.AES128CTR.RISCV64ByteTranspose

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)

def OutsideTransposeRegisters (r : Reg) : Prop := r ≠ 9#5 ∧ ∀ j : Fin 8, r ≠ transposeRegister j

structure TransposeMasks (s : CPU) : Prop where
  bits7 : s.reg 12#5 = 0x00AA00AA00AA00AA#64
  bits14 : s.reg 13#5 = 0x0000CCCC0000CCCC#64
  bits28 : s.reg 8#5 = 0x00000000F0F0F0F0#64
  bytes : ∀ i : Fin 12, s.reg (byteMaskRegister i) = (byteSwapAt i).mask

theorem TransposeMasks.transport {s t : CPU} (masks : TransposeMasks s)
    (same : ∀ r, OutsideTransposeRegisters r → t.reg r = s.reg r) : TransposeMasks t := by
  have outsideByte (i : Fin 12) : OutsideTransposeRegisters (byteMaskRegister i) := by
    unfold OutsideTransposeRegisters
    fin_cases i <;> decide +kernel
  exact ⟨(same 12 (by unfold OutsideTransposeRegisters; decide)).trans masks.bits7,
    (same 13 (by unfold OutsideTransposeRegisters; decide)).trans masks.bits14,
    (same 8 (by unfold OutsideTransposeRegisters; decide)).trans masks.bits28,
    fun i => (same _ (outsideByte i)).trans (masks.bytes i)⟩

private theorem bit_parts (indices : List (Fin 8)) (s : CPU) (distinct : indices.Nodup) (masks : TransposeMasks s) :
    let out := runDecoded (indices.flatMap transposeWordCode) s
    (∀ i : Fin 8, transposeWords out i = if i ∈ indices then transposeBits (transposeWords s i) else transposeWords s i) ∧
    (∀ r, OutsideTransposeRegisters r → out.reg r = s.reg r) ∧
    out.mem = s.mem ∧ out.pc = s.pc + BitVec.ofNat 64 (60 * indices.length) := by
  induction indices generalizing s with
  | nil => simp [runDecoded]
  | cons head tail ih =>
    let next := runDecoded (transposeWordCode head) s
    have valid := List.nodup_cons.mp distinct
    obtain ⟨word, regs, mem, pc⟩ := transpose_word_effect s head masks.bits7 masks.bits14 masks.bits28
    have kept (r : Reg) (outside : OutsideTransposeRegisters r) := regs r outside.1 (outside.2 head)
    obtain ⟨words, kept', mem', pc'⟩ := ih next valid.2 (masks.transport kept)
    simp only [List.flatMap_cons, run_append]
    refine ⟨?_, fun r outside => (kept' r outside).trans (kept r outside), mem'.trans mem, ?_⟩
    · intro j
      rw [words]
      by_cases current : j = head
      · subst j
        rw [if_neg valid.1, if_pos List.mem_cons_self]
        exact word
      · have register : ∀ a b : Fin 8, transposeRegister a = transposeRegister b → a = b := by decide +kernel
        have scratch : ∀ a : Fin 8, transposeRegister a ≠ 9#5 := by decide +kernel
        have stable : transposeWords next j = transposeWords s j :=
          regs (transposeRegister j) (scratch j) (fun eq => current (register _ _ eq))
        rw [stable]
        simp only [List.mem_cons, current, false_or]
    · rw [pc', pc, List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 60#64]

def bitTransposeCode : List Op := (List.finRange 8).flatMap transposeWordCode

theorem bit_transpose_effect (s : CPU) (masks : TransposeMasks s) :
    let out := runDecoded bitTransposeCode s
    transposeWords out = (fun i => transposeBits (transposeWords s i)) ∧
    (∀ r, OutsideTransposeRegisters r → out.reg r = s.reg r) ∧ out.mem = s.mem ∧ out.pc = s.pc + 480#64 := by
  obtain ⟨words, preserved, mem, pc⟩ := bit_parts (List.finRange 8) s (by decide +kernel) masks
  refine ⟨?_, preserved, mem, pc⟩
  funext i
  have inside : i ∈ List.finRange 8 := by fin_cases i <;> decide +kernel
  simpa only [bitTransposeCode, if_pos inside] using words i

private theorem byte_parts (indices : List (Fin 12)) (s : CPU) (masks : TransposeMasks s) :
    let out := runDecoded (indices.flatMap byteSwapCode) s
    transposeWords out = indices.foldl (fun words i => (byteSwapAt i).transform words) (transposeWords s) ∧
    (∀ r, OutsideTransposeRegisters r → out.reg r = s.reg r) ∧ out.mem = s.mem ∧
    out.pc = s.pc + BitVec.ofNat 64 ((indices.map fun i => 18 + byteMaskOpBytes i).sum) := by
  induction indices generalizing s with
  | nil => simp [runDecoded]
  | cons head tail ih =>
    let next := runDecoded (byteSwapCode head) s
    obtain ⟨words, frame, mem, pc⟩ := byte_swap_effect s head (masks.bytes head)
    have kept (r : Reg) (outside : OutsideTransposeRegisters r) := frame r outside.1 outside.2
    obtain ⟨words', frame', mem', pc'⟩ := ih next (masks.transport kept)
    simp only [List.flatMap_cons, run_append, List.foldl_cons]
    refine ⟨?_, fun r outside => (frame' r outside).trans (kept r outside), mem'.trans mem, ?_⟩
    · rw [words', words]
    · rw [pc', pc, List.map_cons, List.sum_cons, BitVec.add_assoc, ← BitVec.ofNat_add]

def byteTransposeCode : List Op := (List.finRange 12).flatMap byteSwapCode

theorem byte_transpose_effect (s : CPU) (masks : TransposeMasks s) :
    let out := runDecoded byteTransposeCode s
    transposeWords out = transposeBytes (transposeWords s) ∧
    (∀ r, OutsideTransposeRegisters r → out.reg r = s.reg r) ∧ out.mem = s.mem ∧ out.pc = s.pc + 248#64 := by
  obtain ⟨words, frame, mem, pc⟩ := byte_parts (List.finRange 12) s masks
  refine ⟨?_, frame, mem, pc⟩
  have table : (List.finRange 12).map byteSwapAt = byteSwaps := by decide +kernel
  rw [transposeBytes, ← table, List.foldl_map]
  exact words

end Crypto.AES128CTR.RISCV64
