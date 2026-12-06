import Proofs.SHA512Block.RISCV64SeedDigestOuter

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (address_delta address_reconstruct read8_of_cell)

def emitDigest (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => emitDigestWord (emitDigest s n)

def hashSlot (s : CPU) (i : Nat) := s.reg 8#5 + BitVec.ofNat 64 (8 * i)
def outputSlot (s : CPU) (i : Nat) := s.reg 9#5 + BitVec.ofNat 64 (8 * i)
def hashValue (s : CPU) (i : Nat) := s.mem.read64 (hashSlot s i)

def DigestDisjoint (s : CPU) : Prop :=
  ∀ i : Fin 8, ∀ j : Fin 8, 64 ≤ (hashSlot s i.val + BitVec.ofNat 64 j.val - s.reg 9#5).toNat

structure DigestEmitView (s out : CPU) (n : Nat) : Prop where
  memory : ∀ i : Fin 8, i.val < n → ∀ j : Fin 8,
    out.mem.read8 (outputSlot s i.val + BitVec.ofNat 64 j.val) =
      ((hashValue s i.val >>> (8 * (7 - j.val))).setWidth 8)
  frame : ∀ p, 8 * n ≤ (p - s.reg 9#5).toNat → out.mem.cells p = s.mem.cells p
  pc : out.pc = s.pc + if n < 8 then 0#64 else 42#64
  index : out.reg 5#5 = BitVec.ofNat 64 (8 * n)
  context : out.reg 8#5 = s.reg 8#5
  output : out.reg 9#5 = s.reg 9#5
  stack : out.reg 2#5 = s.reg 2#5

private theorem earlier_outside (s : CPU) (n i : Nat) (before : i < n) (bound : n < 8)
    (j : Fin 8) :
    8 ≤ (outputSlot s i + BitVec.ofNat 64 j.val - outputSlot s n).toNat := by
  by_contra! overlap
  let addr := outputSlot s i + BitVec.ofNat 64 j.val
  let d := (addr - outputSlot s n).toNat
  have reconstruct : outputSlot s n + BitVec.ofNat 64 d = addr := address_reconstruct _ _
  have indices := j.isLt
  change d < 8 at overlap
  simp only [outputSlot, addr, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_right_inj] at reconstruct
  have equal := congrArg BitVec.toNat reconstruct
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * n + d < 2^64),
    Nat.mod_eq_of_lt (by omega : 8 * i + j.val < 2^64)] at equal
  omega

private theorem next_outside (s : CPU) (n : Nat) (bound : n < 8) (p : Addr)
    (outside : 8 * (n + 1) ≤ (p - s.reg 9#5).toNat) :
    8 ≤ (p - outputSlot s n).toNat := by
  by_contra! overlap
  let d := (p - outputSlot s n).toNat
  have reconstruct : outputSlot s n + BitVec.ofNat 64 d = p := address_reconstruct _ _
  change d < 8 at overlap
  have addr : s.reg 9#5 + BitVec.ofNat 64 (8 * n + d) = p := by
    simpa only [outputSlot, BitVec.ofNat_add, BitVec.add_assoc] using reconstruct
  rw [← addr, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * n + d < 2^64)] at outside
  omega

attribute [local irreducible] emitDigestWord

set_option maxRecDepth 8192 in
theorem emitDigest_effect (s : CPU) (start : s.reg 5#5 = 0#64) (disjoint : DigestDisjoint s)
    (n : Nat) (bound : n ≤ 8) : DigestEmitView s (emitDigest s n) n := by
  induction n with
  | zero =>
    refine ⟨fun _ no => by omega, fun _ _ => rfl, ?_, start, rfl, rfl, rfl⟩
    simp [emitDigest]
  | succ n ih =>
    let mid := emitDigest s n
    let i : Fin 8 := ⟨n, by omega⟩
    have known := ih (by omega)
    have one := emitDigestWord_effect mid i known.index
    have word : mid.mem.read64 (mid.reg 8#5 + BitVec.ofNat 64 (8 * n)) = hashValue s n := by
      unfold hashValue
      rw [show mid.reg 8#5 = _ from known.context]
      apply read64_eq_of_cells
      intro j
      exact known.frame _ ((by omega : 8 * n ≤ 64).trans (disjoint i j))
    have write : (emitDigestWord mid).mem =
        writeBigWordPrefix mid.mem (outputSlot s n + 7#64) (hashValue s n) 8 := by
      have newer : (emitDigestWord mid).mem = writeBigWordPrefix mid.mem
          (mid.reg 9#5 + BitVec.ofNat 64 (8 * n) + 7#64)
          (mid.mem.read64 (mid.reg 8#5 + BitVec.ofNat 64 (8 * n))) 8 := one.memory
      rw [newer, show mid.reg 9#5 = _ from known.output, word]
      rfl
    change DigestEmitView s (emitDigestWord mid) (n + 1)
    refine ⟨?_, ?_, ?_, one.index, one.context.trans known.context,
      one.output.trans known.output, one.stack.trans known.stack⟩
    · intro k upto j
      rw [write]
      by_cases newest : k.val = n
      · rw [newest]
        exact writeBigWord_bytes _ _ _ j
      · have before : k.val < n := by omega
        have outside := earlier_outside s n k.val before (by omega) j
        have cells := writeBigWordPrefix_outside mid.mem (outputSlot s n) (hashValue s n) 8
          (by decide) _ outside
        exact (read8_of_cell _ cells).trans (known.memory k before j)
    · intro p outside
      rw [write]
      have remains := writeBigWordPrefix_outside mid.mem (outputSlot s n) (hashValue s n) 8 (by decide)
        p (next_outside s n (by omega) p outside)
      exact remains.trans (known.frame p (by omega))
    · have currentPC : mid.pc = s.pc := known.pc.trans (by simp [show n < 8 by omega])
      rw [one.pc, currentPC]

end Crypto.SHA512Block.RISCV64
