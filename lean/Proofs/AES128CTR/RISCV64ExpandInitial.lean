import Proofs.AES128CTR.RISCV64RawLoop

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Reference (AES128Key)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells read64_byte writeWords_outside)
open Crypto.ARM64.Imported (write64_byte write64_cells_outside read32_byte read8_of_cell)

structure ExpandKeyInput (s : CPU) : Prop where
  outsideSaved : ∀ i : Fin 16, 104 ≤ (s.reg 10#5 + BitVec.ofNat 64 i.val - savedBase s).toNat
  outsideCopy : ∀ j : Fin 8, 8 ≤ (s.reg 10#5 + 8#64 + BitVec.ofNat 64 j.val - expandStack s).toNat

def expandCopiedMemory (s : CPU) : Crypto.RISCV64.Memory :=
  ((expandSavedMemory s).write64 (expandStack s) (s.mem.read64 (s.reg 10#5))).write64
    (expandStack s + 8#64) (s.mem.read64 (s.reg 10#5 + 8#64))

private theorem source_add (p : BitVec 64) (i : Fin 8) :
    p + 8#64 + BitVec.ofNat 64 i.val = p + BitVec.ofNat 64 (8 + i.val) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem expand_prepared_memory (base : BitVec 64) (s : CPU) (pc : s.pc = expandPC base 0) (access : ExpandKeyInput s) :
    (expandPrepare s).mem = expandCopiedMemory s := by
  have low : (expandSavedMemory s).read64 (s.reg 10#5) = s.mem.read64 (s.reg 10#5) := by
    apply read64_eq_of_cells
    intro j
    exact writeWords_outside _ _ _ _ _ (access.outsideSaved ⟨j.val, by have := j.isLt; omega⟩)
  have high : ((expandSavedMemory s).write64 (expandStack s) (s.mem.read64 (s.reg 10#5))).read64 (s.reg 10#5 + 8#64) =
      s.mem.read64 (s.reg 10#5 + 8#64) := by
    apply read64_eq_of_cells
    intro j
    refine (write64_cells_outside _ _ _ _ (access.outsideCopy j)).trans ?_
    rw [source_add (s.reg 10#5) j]
    exact writeWords_outside _ _ _ _ _ (access.outsideSaved ⟨8 + j.val, by have := j.isLt; omega⟩)
  have memory := (expand_prepare_effect base s pc).2.2.2.2.2.1
  rw [memory, low, high]
  rfl

private theorem copied_byte (s : CPU) (i : Fin 16) :
    (expandCopiedMemory s).read8 (expandStack s + BitVec.ofNat 64 i.val) =
      s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) := by
  by_cases low : i.val < 8
  · let j : Fin 8 := ⟨i.val, low⟩
    have apart : 8 ≤ (expandStack s + BitVec.ofNat 64 i.val - (expandStack s + 8#64)).toNat := by
      rw [Crypto.ARM64.Imported.bv_add_sub_add_left, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2 ^ 64)]
      change 8 ≤ ((2 ^ 64 - 8) + i.val) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    let first := (expandSavedMemory s).write64 (expandStack s) (s.mem.read64 (s.reg 10#5))
    have stable : (expandCopiedMemory s).read8 (expandStack s + BitVec.ofNat 64 i.val) =
        first.read8 (expandStack s + BitVec.ofNat 64 i.val) :=
      read8_of_cell _ (write64_cells_outside _ _ _ _ apart)
    rw [stable]
    change first.read8 (expandStack s + BitVec.ofNat 64 j.val) = s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val)
    unfold first
    rw [write64_byte, read64_byte]
  · let j : Fin 8 := ⟨i.val - 8, by have := i.isLt; omega⟩
    have split (p : BitVec 64) : p + 8#64 + BitVec.ofNat 64 j.val = p + BitVec.ofNat 64 i.val := by
      rw [source_add, show 8 + j.val = i.val by dsimp only [j]; omega]
    rw [← split (expandStack s), ← split (s.reg 10#5), expandCopiedMemory, write64_byte, read64_byte]

theorem expand_prepared_words (base : BitVec 64) (s : CPU) (key : AES128Key) (pc : s.pc = expandPC base 0)
    (access : ExpandKeyInput s) (encoded : ∀ i : Fin 16, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) = key[i].toBitVec)
    (i : Fin 44) (first : i.val < 4) : rawWord (expandPrepare s) i.val = (initialWords key).getD i.val 0 := by
  have stack := (expand_prepare_effect base s pc).2.2.2.2.1
  let prepared := expandPrepare s
  have get : (initialWords key).getD i.val 0 = packWord (Vector.ofFn fun j : Fin 4 =>
      key[4 * i.val + j.val]'(by change _ < 16; have := j.isLt; omega)) := by
    simp [initialWords, Array.getD, first]
  have octet (j : Fin 4) : prepared.mem.read8 (rawWordAddress prepared i.val + BitVec.ofNat 64 j.val) =
      (key[4 * i.val + j.val]'(by change _ < 16; have := j.isLt; omega)).toBitVec := by
    let k : Fin 16 := ⟨4 * i.val + j.val, by have := j.isLt; omega⟩
    have addr : rawWordAddress prepared i.val + BitVec.ofNat 64 j.val = expandStack s + BitVec.ofNat 64 k.val := by
      unfold rawWordAddress
      rw [show prepared.reg 2#5 = _ from stack, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [addr, show prepared.mem = _ from expand_prepared_memory base s pc access, copied_byte]
    exact encoded k
  rw [get]
  apply wordBytes_injective
  rw [wordBytes_packWord]
  apply Vector.ext
  intro j fits
  simp only [wordBytes, Vector.getElem_ofFn]
  change UInt8.ofBitVec ((rawWord prepared i.val).extractLsb' (8 * j) 8) = _
  rw [rawWord, read32_byte _ _ ⟨j, fits⟩, octet ⟨j, fits⟩, UInt8.ofBitVec_toBitVec]

end Crypto.AES128CTR.RISCV64
