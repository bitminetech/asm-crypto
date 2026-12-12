import Proofs.Ed25519Hash.RISCV64Opening
import Proofs.HMACSHA256.EncodedByteList

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_byte writeWords_outside read64_byte read64_eq_of_cells)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)
open Crypto.ARM64.Imported (read8_of_cell)

def descriptorAddress (s : CPU) : Addr := frameBase s + 208#64

private def headerWord (words i : Nat) : Addr :=
  if i = 0 then 88 else if i = 1 then 24 else BitVec.ofNat 64 (8 * words)

private theorem headerMemory {base : Addr} {s : CPU} {words : Nat} (shape : OpenedView s base words) :
    (opened s).mem = writeWords (entered s).mem (descriptorAddress s) (headerWord words) 3 := by
  have effect := header_effect (entered s)
  have count := effect.2.2.2.1.symm.trans shape.length
  change (Crypto.Poly1305.RISCV64.execute wrapperHeader (entered s)).mem = _
  rw [effect.2.2.2.2.2.2.2, count, entered_stack]
  simp only [descriptorAddress, headerWord, writeWords, BitVec.add_assoc]
  rfl

private theorem copiedMemory {base : Addr} {s : CPU} {words : Nat} (shape : OpenedView s base words)
    (place : PrefixPlacement (opened s) words) :
    (copied s words).mem = writeWords (opened s).mem (descriptorAddress s + 24#64)
      (fun i => (opened s).mem.read64 (s.reg 10#5 + BitVec.ofNat 64 (8 * i))) words := by
  change (copyPrefix (opened s) words).mem = _
  rw [(prefix_effect _ _ place words (Nat.le_refl _)).memory]
  change writeWords _ ((opened s).reg 11#5)
    (fun i => (opened s).mem.read64 ((opened s).reg 10#5 + BitVec.ofNat 64 (8 * i))) _ = _
  rw [shape.destination, shape.source, descriptorAddress, BitVec.add_assoc]
  rfl

private theorem copiedHeader {base : Addr} {s : CPU} {words : Nat} (shape : OpenedView s base words)
    (place : PrefixPlacement (opened s) words) (i : Nat) (fit : i < 3) :
    (copied s words).mem.read64 (descriptorAddress s + BitVec.ofNat 64 (8 * i)) = headerWord words i := by
  rw [← writeWords_word (entered s).mem (descriptorAddress s) (headerWord words) 3 i fit (by decide), ← headerMemory shape]
  apply read64_eq_of_cells
  intro j
  rw [copiedMemory shape place]
  apply writeWords_outside
  have addr :
      (descriptorAddress s + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val -
        (descriptorAddress s + 24#64)) = BitVec.ofNat 64 (8 * i + j.val) - 24#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    bv_omega
  rw [addr, BitVec.toNat_sub]
  have room : 8 * i + j.val < 24 := by have := j.isLt; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * i + j.val < 2 ^ 64 by omega)]
  change 8 * words ≤ (2 ^ 64 - 24 + (8 * i + j.val)) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega)]
  rcases place.length with rfl | rfl <;> omega

theorem copied_descriptor {base : Addr} {s : CPU} {words : Nat} {P : Addr → Prop}
    (shape : OpenedView s base words) (place : PrefixPlacement (opened s) words)
    (front : BorrowedSailTrace P s (openedEvents s) (opened s)) (bytes : ByteArray)
    (width : bytes.size = 8 * words)
    (prefixBytes : ∀ i : Fin bytes.size, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) =
      bytes[i.val]!.toBitVec)
    (prefixShared : ∀ i : Fin bytes.size, ((s.mem.perm (s.reg 10#5 + BitVec.ofNat 64 i.val)).w &&
      !(s.mem.perm (s.reg 10#5 + BitVec.ofNat 64 i.val)).x) = false) :
    EncodedByteList (copied s words).mem (descriptorAddress s) (prefixDescriptor bytes) := by
  constructor
  · simpa [headerWord, prefixDescriptor] using copiedHeader shape place 0 (by decide)
  · exact copiedHeader shape place 1 (by decide)
  · simpa [headerWord, prefixDescriptor, width] using copiedHeader shape place 2 (by decide)
  · intro i
    change Fin bytes.size at i
    let index := i.val / 8
    let byte : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
    have reconstruct : 8 * index + byte.val = i.val := Nat.div_add_mod _ _
    have fits : index < words := by
      have bound : i.val < 8 * words := by simpa only [← width] using i.isLt
      omega
    have wordBound : 8 * words < 2^64 := by rcases place.length with rfl | rfl <;> decide
    change (copied s words).mem.read8 (descriptorAddress s + BitVec.ofNat 64 (24 + i.val)) = _
    rw [copiedMemory shape place]
    have address :
        descriptorAddress s + BitVec.ofNat 64 (24 + i.val) =
          descriptorAddress s + 24#64 + BitVec.ofNat 64 (8 * index) + BitVec.ofNat 64 byte.val := by
      rw [show i.val = 8 * index + byte.val from reconstruct.symm]
      simp only [BitVec.ofNat_add, BitVec.add_assoc]
    rw [address, writeWords_byte _ _ _ _ _ byte fits wordBound, read64_byte,
      BitVec.add_assoc, ← BitVec.ofNat_add, reconstruct]
    exact (read8_of_cell _ (front.keepsUnwritable _ (prefixShared i))).trans (prefixBytes i)

end Crypto.Ed25519.Hash.RISCV64
