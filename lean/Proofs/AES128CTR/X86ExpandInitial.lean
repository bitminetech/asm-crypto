import Proofs.AES128CTR.X86RawLoop

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Reference (AES128Key)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open Crypto.X86_64 (byteView byteView_read byteView_read32 byteView_write64 byteView_read64)
open Crypto.ARM64.Imported (write64_byte write64_cells_outside read32_byte)

structure ExpandKeyInput (s : Cpu) : Prop where
  outsideSaved : ∀ i : Fin 16, 48 ≤ (s.regs.get .rdi + BitVec.ofNat 64 i.val - savedBase s).toNat
  outsideCopy : ∀ j : Fin 8, 8 ≤ (s.regs.get .rdi + 8#64 + BitVec.ofNat 64 j.val - expandStack s).toNat

private theorem source_add (p : Val) (i : Fin 8) :
    p + 8#64 + BitVec.ofNat 64 i.val = p + BitVec.ofNat 64 (8 + i.val) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem copy_words (s : Cpu) (access : ExpandKeyInput s) :
    let saved := pushedMemory s 6
    let key := s.regs.get .rdi
    let stack := expandStack s
    let copy := saved.writeSize .q stack (saved.readSize .q key)
    copy.writeSize .q (stack + 8#64) (copy.readSize .q (key + 8#64)) =
      (saved.writeSize .q stack (s.mem.readSize .q key)).writeSize .q (stack + 8#64) (s.mem.readSize .q (key + 8#64)) := by
  have low : (pushedMemory s 6).readSize .q (s.regs.get .rdi) = s.mem.readSize .q (s.regs.get .rdi) := by
    apply Mem.readN_congr _ _ _ 8
    intro j fits
    exact encrypt4_pushes_outside s _ (access.outsideSaved ⟨j, by omega⟩)
  have high :
      ((pushedMemory s 6).writeSize .q (expandStack s) (s.mem.readSize .q (s.regs.get .rdi))).readSize .q
        (s.regs.get .rdi + 8#64) = s.mem.readSize .q (s.regs.get .rdi + 8#64) := by
    apply Mem.readN_congr _ _ _ 8
    intro j fits
    let byte : Fin 8 := ⟨j, fits⟩
    have addr := source_add (s.regs.get .rdi) byte
    exact (Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ (access.outsideCopy byte)).trans
      (encrypt4_pushes_outside s _ (by rw [addr]; exact access.outsideSaved ⟨8 + j, by omega⟩))
  dsimp only
  rw [low, high]

private theorem copied_byte (s : Cpu) (i : Fin 16) :
    let saved := pushedMemory s 6
    let stack := expandStack s
    let key := s.regs.get .rdi
    ((saved.writeSize .q stack (s.mem.readSize .q key)).writeSize .q (stack + 8#64) (s.mem.readSize .q (key + 8#64))).read
      (stack + BitVec.ofNat 64 i.val) = s.mem.read (key + BitVec.ofNat 64 i.val) := by
  dsimp only
  rw [← byteView_read, byteView_write64, byteView_write64, byteView_read64, byteView_read64, ← byteView_read]
  by_cases low : i.val < 8
  · let k : Fin 8 := ⟨i.val, low⟩
    have apart : 8 ≤ (expandStack s + BitVec.ofNat 64 i.val - (expandStack s + 8#64)).toNat := by
      rw [← show BitVec.ofNat 64 8 = 8#64 from rfl, Crypto.ARM64.Imported.bv_add_sub_add_left, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2 ^ 64)]
      change 8 ≤ ((2 ^ 64 - 8) + i.val) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    let low := (byteView (pushedMemory s 6)).write64 (expandStack s) ((byteView s.mem).read64 (s.regs.get .rdi))
    have held := write64_cells_outside low (expandStack s + 8#64)
      (expandStack s + BitVec.ofNat 64 i.val) ((byteView s.mem).read64 (s.regs.get .rdi + 8#64)) apart
    unfold Arm64.Memory.read8
    rw [held]
    change ((byteView (pushedMemory s 6)).write64 (expandStack s)
      ((byteView s.mem).read64 (s.regs.get .rdi))).read8 (expandStack s + BitVec.ofNat 64 k.val) =
      (byteView s.mem).read8 (s.regs.get .rdi + BitVec.ofNat 64 k.val)
    rw [write64_byte, read64_byte]
  · let k : Fin 8 := ⟨i.val - 8, by have := i.isLt; omega⟩
    have split (p : Val) : p + 8#64 + BitVec.ofNat 64 k.val = p + BitVec.ofNat 64 i.val := by
      rw [source_add, show 8 + k.val = i.val by dsimp only [k]; omega]
    rw [← split (expandStack s), ← split (s.regs.get .rdi), write64_byte, read64_byte]

theorem expand_prepared_words (base : Val) (s : Cpu) (key : AES128Key) (live : s.ms = none)
    (pc : s.rip = expandPC base 0) (access : ExpandKeyInput s)
    (encoded : ∀ i : Fin 16, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) = key[i].toBitVec)
    (i : Fin 44) (first : i.val < 4) :
    rawWord (expandPrepare s) i.val = (initialWords key).getD i.val 0 := by
  have summary := expand_prepare_effect base s live pc
  have memory := summary.2.2.2.2.2.1
  have stack := summary.2.2.2.2.1
  rw [copy_words s access] at memory
  let prepared := expandPrepare s
  have get : (initialWords key).getD i.val 0 = packWord (Vector.ofFn fun j : Fin 4 =>
      key[4 * i.val + j.val]'(by change _ < 16; have := j.isLt; omega)) := by
    simp [initialWords, Array.getD, first]
  have octet (j : Fin 4) :
      prepared.mem.read (rawWordAddress prepared i.val + BitVec.ofNat 64 j.val) =
      (key[4 * i.val + j.val]'(by change _ < 16; have := j.isLt; omega)).toBitVec := by
    let k : Fin 16 := ⟨4 * i.val + j.val, by have := j.isLt; omega⟩
    have addr : rawWordAddress prepared i.val + BitVec.ofNat 64 j.val = expandStack s + BitVec.ofNat 64 k.val := by
      unfold rawWordAddress
      rw [show prepared.regs.get .rsp = _ from stack, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [addr, show prepared.mem = _ from memory, copied_byte]
    exact encoded k
  rw [get]
  apply wordBytes_injective
  rw [wordBytes_packWord]
  apply Vector.ext
  intro j fits
  simp only [wordBytes, Vector.getElem_ofFn]
  change UInt8.ofBitVec ((rawWord prepared i.val).extractLsb' (8 * j) 8) = _
  rw [rawWord, byteView_read32, read32_byte _ _ ⟨j, fits⟩, byteView_read, octet ⟨j, fits⟩, UInt8.ofBitVec_toBitVec]

end Crypto.AES128CTR.X86_64
