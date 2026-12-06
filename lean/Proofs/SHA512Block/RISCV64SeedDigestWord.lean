import Proofs.SHA512Block.RISCV64SeedDigestByte

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.ARM64.Imported (read8_write8 cells_write8_outside address_delta)

def digestWordRun (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => execute digestByte (digestWordRun s n)

def writeBigWordPrefix (m : Arm64.Memory) (last : Addr) (word : Addr) : Nat → Arm64.Memory
  | 0 => m
  | n + 1 => (writeBigWordPrefix m last word n).write8 (last - BitVec.ofNat 64 n)
    ((word >>> (8 * n)).setWidth 8)

structure DigestWordView (s out : CPU) (n : Nat) : Prop where
  memory : out.mem = writeBigWordPrefix s.mem (s.reg 28#5) (s.reg 7#5) n
  word : out.reg 7#5 = s.reg 7#5 >>> (8 * n)
  cursor : out.reg 28#5 = s.reg 28#5 - BitVec.ofNat 64 n
  count : out.reg 29#5 = BitVec.ofNat 64 (8 - n)
  pc : out.pc = s.pc + (if n < 8 then 0#64 else 16#64)
  context : out.reg 8#5 = s.reg 8#5
  output : out.reg 9#5 = s.reg 9#5
  stack : out.reg 2#5 = s.reg 2#5
  outerIndex : out.reg 5#5 = s.reg 5#5

set_option maxRecDepth 8192 in
theorem digestWord_effect (s : CPU) (initial : s.reg 29#5 = 8#64) (n : Nat) (bound : n ≤ 8) :
    DigestWordView s (digestWordRun s n) n := by
  induction n with
  | zero => refine ⟨rfl, ?_, ?_, initial, ?_, rfl, rfl, rfl, rfl⟩ <;> simp [digestWordRun]
  | succ n ih =>
    let mid := digestWordRun s n
    have prior := ih (by omega)
    have count : mid.reg 29#5 = BitVec.ofNat 64 ((8 - (n + 1)) + 1) := by
      rw [show mid.reg 29#5 = _ from prior.count, show 8 - (n + 1) + 1 = 8 - n by omega]
    have one := digestByte_effect mid (8 - (n + 1)) (by omega) count
    change DigestWordView s (execute digestByte mid) (n + 1)
    refine ⟨?_, ?_, ?_, one.count, ?_, one.context.trans prior.context,
      one.output.trans prior.output, one.stack.trans prior.stack, one.outerIndex.trans prior.outerIndex⟩
    · rw [one.memory, show mid.mem = _ from prior.memory, show mid.reg 28#5 = _ from prior.cursor,
        show mid.reg 7#5 = _ from prior.word]
      rfl
    · rw [one.word, show mid.reg 7#5 = _ from prior.word, ← BitVec.shiftRight_add, Nat.mul_succ]
    · rw [one.cursor, show mid.reg 28#5 = _ from prior.cursor, BitVec.ofNat_add, BitVec.sub_sub]
    · have midPc : mid.pc = s.pc := prior.pc.trans (by simp [show n < 8 by omega])
      rw [one.pc, midPc]
      simp only [show 8 - (n + 1) = 0 ↔ ¬n + 1 < 8 by omega]
      by_cases before : n + 1 < 8 <;> simp [before]

private theorem wordAddress (base : Addr) (i : Fin 8) :
    base + 7#64 - BitVec.ofNat 64 i.val = base + BitVec.ofNat 64 (7 - i.val) := by
  have relative : ∀ k : Fin 8, 7#64 - BitVec.ofNat 64 k.val = BitVec.ofNat 64 (7 - k.val) :=
    by decide +kernel
  have split : base + 7#64 - BitVec.ofNat 64 i.val = base + (7#64 - BitVec.ofNat 64 i.val) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [split, relative i]

theorem writeBigWordPrefix_outside (m : Arm64.Memory) (base word : Addr) (n : Nat) (bound : n ≤ 8)
    (p : Addr) (outside : 8 ≤ (p - base).toNat) :
    (writeBigWordPrefix m (base + 7#64) word n).cells p = m.cells p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have i : Fin 8 := ⟨n, by omega⟩
    have address : base + 7#64 - BitVec.ofNat 64 n = base + BitVec.ofNat 64 (7 - n) := wordAddress base ⟨n, by omega⟩
    have apart : p ≠ base + 7#64 - BitVec.ofNat 64 n := by
      rw [address]
      intro eq
      rw [eq, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 7 - n < 2^64)] at outside
      omega
    unfold writeBigWordPrefix
    exact (cells_write8_outside _ _ _ _ apart).trans (ih (by omega))

theorem writeBigWord_bytes (m : Arm64.Memory) (base word : Addr) (j : Fin 8) :
    (writeBigWordPrefix m (base + 7#64) word 8).read8 (base + BitVec.ofNat 64 j.val) =
    ((word >>> (8 * (7 - j.val))).setWidth 8) := by
  fin_cases j <;> simp (config := {decide := true}) [writeBigWordPrefix, read8_write8,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Crypto.SHA512Block.RISCV64
