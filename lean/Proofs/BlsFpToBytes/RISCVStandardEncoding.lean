import Proofs.BlsFpToBytes.RISCVStandardEntry
import Proofs.BlsFpToBytes.Reversal

namespace Crypto.BlsFpToBytes.RISCV64.StandardCall

open Crypto.RISCV64 (CPU Reg Addr Memory)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)

private theorem reverse_byte (w : Addr) (i : Fin 8) :
    (w >>> (BitVec.ofNat 6 (8 * (7 - i.val))).toNat).setWidth 8 =
      (Arm64.rev64 w).extractLsb' (8 * i.val) 8 := by
  rw [Crypto.ARM64.Imported.rev64_byte, BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

theorem store_byte (s : CPU) (base i : Nat) :
    let out := execute (encodeByte base i) s
    out.mem = s.mem.write8 (s.reg 9#5 + BitVec.ofNat 64 (base + i))
      ((s.reg 5#5 >>> (BitVec.ofNat 6 (8 * (7 - i))).toNat).setWidth 8) ∧
    out.pc = s.pc + 8#64 ∧ (∀ r : Reg, r ≠ 6#5 → out.reg r = s.reg r) := by
  let shifted := s.reg 5#5 >>> (BitVec.ofNat 6 (8 * (7 - i))).toNat
  let next := (s.advance 4).put 6#5 shifted
  have shape : execute (encodeByte base i) s =
      (next.advance 4).write (s.mem.write8 (next.reg 9#5 + BitVec.ofNat 64 (base + i)) ((next.reg 6#5).setWidth 8)) := rfl
  dsimp only
  rw [shape]
  refine ⟨?_, ?_, ?_⟩
  · simp (config := {decide := true}) [next, shifted, Crypto.RISCV64.reg_put]
  · simp [next, BitVec.add_assoc]
  · intro r keep
    by_cases zero : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero s).symm
    · simp [next, Crypto.RISCV64.reg_put, zero, keep]

private def writes (m : Memory) (dst value : Addr) : Nat → Memory
  | 0 => m
  | i + 1 => (writes m dst value i).write8 (dst + BitVec.ofNat 64 i) (value.extractLsb' (8 * i) 8)

attribute [local irreducible] execute

private theorem encode_prefix (s : CPU) (base n : Nat) (count : n ≤ 8) :
    let out := execute ((List.range n).flatMap (encodeByte base)) s
    out.mem = writes s.mem (s.reg 9#5 + BitVec.ofNat 64 base) (Arm64.rev64 (s.reg 5#5)) n ∧
    out.pc = s.pc + BitVec.ofNat 64 (8 * n) ∧ (∀ r : Reg, r ≠ 6#5 → out.reg r = s.reg r) := by
  induction n with
  | zero =>
    have nil (t : CPU) : execute [] t = t := by simp only [execute, List.foldl_nil]
    simp [List.range_zero, List.flatMap_nil, nil, writes]
  | succ n ih =>
    let prev := execute ((List.range n).flatMap (encodeByte base)) s
    obtain ⟨mem, pc, regs⟩ := ih (by omega)
    obtain ⟨stored, after, final⟩ := store_byte prev base n
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, execute_append]
    refine ⟨?_, ?_, fun r away => (final r away).trans (regs r away)⟩
    · change (execute (encodeByte base n) prev).mem = _
      rw [stored, show prev.mem = _ from mem, regs 9#5 (by decide), regs 5#5 (by decide), writes,
        BitVec.ofNat_add, BitVec.add_assoc]
      have byte := reverse_byte (s.reg 5#5) ⟨n, by omega⟩
      rw [show (s.reg 5#5 >>> (BitVec.ofNat 6 (8 * (7 - n))).toNat).setWidth 8 = _ from byte]
    · rw [after, show prev.pc = _ from pc, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]

theorem encode_word (s : CPU) (base : Nat) :
    let out := execute ((List.range 8).flatMap (encodeByte base)) s
    out.mem = s.mem.write64 (s.reg 9#5 + BitVec.ofNat 64 base) (Arm64.rev64 (s.reg 5#5)) ∧
    out.pc = s.pc + 64#64 ∧ (∀ r : Reg, r ≠ 6#5 → out.reg r = s.reg r) := by
  have bytes (m : Memory) (a w : Addr) : writes m a w 8 = m.write64 a w := rfl
  simpa only [bytes] using encode_prefix s base 8 (by decide)

end Crypto.BlsFpToBytes.RISCV64.StandardCall
