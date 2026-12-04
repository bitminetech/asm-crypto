import Proofs.AES128GHASH.RISCV64.Tail
import Proofs.AES128CTR.RISCV64RegisterFrame
import Proofs.HMACSHA256.ARM64Memory

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte writeWords_outside)

def tailRegs : List Reg := [1, 2, 3, 4, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

private theorem run_keeps (code : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) (r : Reg)
    (kept : code.all (fun op => decide (op.registerTarget ≠ some r)) = true) :
    (runDecoded code s).reg r = s.reg r := by
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro op contained
  exact of_decide_eq_true (List.all_eq_true.mp kept op contained)

private theorem copy_keeps (s : CPU) (n : Nat) (r : Reg) (member : r ∈ tailRegs) :
    (runCopies s n).reg r = s.reg r := by
  have all : tailRegs.all (fun r => copyTailByte.all (fun op => decide (op.registerTarget ≠ some r))) = true :=
    by decide +kernel
  have kept := List.all_eq_true.mp all r member
  induction n with
  | zero => rfl
  | succ n ih => exact (run_keeps copyTailByte (runCopies s n) r kept).trans ih

private theorem zeroed (s : CPU) :
    (runDecoded clearTail s).mem = writeWords s.mem (s.reg 2#5) (fun _ => 0#64) 2 := by
  have m := (clear_effect s).1
  rw [m]
  simp only [writeWords, Nat.reduceMul, BitVec.add_zero]

private theorem clear_byte_zero (s : CPU) (i : Nat) (fits : i < 16) :
    (runDecoded clearTail s).mem.read8 (s.reg 2#5 + BitVec.ofNat 64 i) = 0#8 := by
  let j : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩
  have addr : s.reg 2#5 + BitVec.ofNat 64 i =
      (s.reg 2#5 + BitVec.ofNat 64 (8 * (i / 8))) + BitVec.ofNat 64 j.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    dsimp [j]
    omega
  rw [zeroed, addr, writeWords_byte _ _ _ 2 (i / 8) j (by omega) (by decide)]
  simp

def prepareTail (s : CPU) (length : Nat) : CPU :=
  runDecoded selectTail (runCopies (runDecoded clearTail s) length)

structure Padded (s out : CPU) (length : Nat) : Prop where
  source : out.reg 12#5 = s.reg 2#5
  count : out.reg 13#5 = 16#64
  stack : out.reg 2#5 = s.reg 2#5
  pc : out.pc = s.pc + 32#64
  scratch : ∀ i < 16, out.mem.read8 (s.reg 2#5 + BitVec.ofNat 64 i) =
    if i < length then s.mem.read8 (s.reg 12#5 + BitVec.ofNat 64 i) else 0#8
  frame : ∀ p, 16 ≤ (p - s.reg 2#5).toNat → out.mem.cells p = s.mem.cells p
  preserved : ∀ r ∈ tailRegs, out.reg r = s.reg r

theorem prepare_tail_effect (s : CPU) (length : Nat) (len : s.reg 13#5 = BitVec.ofNat 64 length)
    (positive : 0 < length) (short : length < 16)
    (apart : ∀ i < length, 16 ≤ (s.reg 12#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat) :
    Padded s (prepareTail s length) length := by
  let cleared := runDecoded clearTail s
  let copied := runCopies cleared length
  have clearSafe : (tailRegs ++ [12#5, 13#5]).all (fun r => clearTail.all
      (fun op => decide (op.registerTarget ≠ some r))) = true := by decide +kernel
  have clearedKeeps (r : Reg) (kept : r ∈ tailRegs ++ [12#5, 13#5]) : cleared.reg r = s.reg r :=
    run_keeps clearTail s r (List.all_eq_true.mp clearSafe r kept)
  have clearStack : cleared.reg 2#5 = s.reg 2#5 := clearedKeeps 2#5 (by decide)
  have clearSource : cleared.reg 12#5 = s.reg 12#5 := clearedKeeps 12#5 (by decide)
  have clearCount : cleared.reg 13#5 = BitVec.ofNat 64 length :=
    (clearedKeeps 13#5 (by decide)).trans len
  have frame (p : Addr) (outside : 16 ≤ (p - s.reg 2#5).toNat) : cleared.mem.cells p = s.mem.cells p := by
    change (runDecoded clearTail s).mem.cells p = _
    rw [zeroed]
    exact writeWords_outside _ _ _ 2 p outside
  have thisCopy : CopyPrefix cleared copied length length := by
    apply copied_prefix cleared length length clearCount (clear_effect s).2.1 short (by omega)
    intro i hi
    rw [clearStack, clearSource]
    exact Nat.le_trans (by omega) (apart i hi)
  obtain ⟨source, count, mem, pc⟩ := select_effect copied
  have selectedKeeps (r : Reg) (kept : r ∈ tailRegs) :
      (runDecoded selectTail copied).reg r = s.reg r := by
    have selectSafe : tailRegs.all (fun r => selectTail.all (fun op => decide (op.registerTarget ≠ some r))) = true :=
      by decide +kernel
    exact (run_keeps selectTail copied r (List.all_eq_true.mp selectSafe r kept)).trans
      ((copy_keeps cleared length r kept).trans (clearedKeeps r (List.mem_append_left _ kept)))
  refine ⟨source.trans (thisCopy.stack.trans clearStack), count, selectedKeeps 2#5 (by decide), ?_, ?_, ?_,
    selectedKeeps⟩
  · have clearedPC : cleared.pc = s.pc + 6#64 := (clear_effect s).2.2
    have copiedPC : copied.pc = cleared.pc + 22#64 := by simpa [positive] using thisCopy.pc
    change (runDecoded selectTail copied).pc = _
    rw [pc, copiedPC, clearedPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · intro i hi
    change (runDecoded selectTail copied).mem.read8 _ = _
    rw [mem, ← clearStack]
    by_cases present : i < length
    · rw [if_pos present, thisCopy.bytes i present, clearSource]
      exact read8_of_cell _ (frame _ (apart i present))
    · rw [if_neg present]
      have outside : length ≤ ((cleared.reg 2#5 + BitVec.ofNat 64 i) - cleared.reg 2#5).toNat := by
        rw [Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
        omega
      exact (read8_of_cell _ (thisCopy.frame _ outside)).trans (by
        rw [clearStack]
        exact clear_byte_zero s i hi)
  · intro p outside
    change (runDecoded selectTail copied).mem.cells p = _
    rw [mem]
    exact (thisCopy.frame p (by rw [clearStack]; omega)).trans (frame p outside)

#print axioms prepare_tail_effect
end AES128GHASH.RV64
