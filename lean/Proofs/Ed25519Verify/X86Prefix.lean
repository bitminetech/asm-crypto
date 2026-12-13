import Proofs.Ed25519Verify.X86RootVector
import Proofs.Ed25519PointEncode.ARM64ByteWords

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointDecode.X86_64 (inputBytes)
open Crypto.Ed25519.PointEncode (Encoding)
open Native (vectorRun)

def hashPrefix (root : Cpu) : ByteArray :=
  ⟨(signatureR root ++ inputBytes root).toArray⟩

theorem hashPrefix_size (root : Cpu) : (hashPrefix root).size = 64 := by
  simp [hashPrefix, ByteArray.size]

private theorem bytes_at {n : Nat} (bytes : Vector UInt8 n) (i : Fin n) :
    (ByteArray.mk bytes.toArray)[i.val]! = bytes[i.val] := by
  have fit : i.val < (ByteArray.mk bytes.toArray).size := by
    change i.val < bytes.toArray.size
    rw [Vector.size_toArray]
    exact i.isLt
  have bound := getElem!_pos (ByteArray.mk bytes.toArray) (i.val : Nat) fit
  rw [bound, ByteArray.getElem_eq_getElem_data, Vector.getElem_toArray]

attribute [local irreducible] signatureR inputBytes in
private theorem prefix_at (root : Cpu) (i : Fin 64) :
    (hashPrefix root)[i.val]! = (signatureR root ++ inputBytes root)[i.val] := by
  unfold hashPrefix
  exact bytes_at (signatureR root ++ inputBytes root) i

theorem field_byte (s : Cpu) (p : Val) (i : Fin 32) :
    (fieldAt s p)[i.val].toBitVec = s.mem.read (p + BitVec.ofNat 64 i.val) := by
  have watched := Crypto.Ed25519.PointEncode.ARM64.readWords_byte (byteView s.mem) p i
  have eq : Crypto.X25519.Add.ARM64.readWords (byteView s.mem) p =
      Crypto.X25519.Add.X86_64.memoryWords s p := by
    simp only [Crypto.X25519.Add.ARM64.readWords, Crypto.X25519.Add.X86_64.memoryWords, byteView_read64]
  rw [eq] at watched
  exact congrArg UInt8.toBitVec watched

private theorem write_inside {profile base scope root t seen off}
    (c : EntryInput profile base scope root) (cursor : Cursor base root scope seen t off)
    (offset : Nat) (bound : offset+16 ≤ 616) (j : Nat) (fit : j < 16) :
    (frame root).Contains (t.regs.get .rsp + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) := by
  have h := c.frameOffset 1176 616 (offset+j) (by decide) (by omega)
  rw [cursor.regs.stack, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h

private theorem prefix_same_key {profile base scope root t seen off}
    (c : EntryInput profile base scope root) (cursor : Cursor base root scope seen t off)
    {p : Val} (key : (keyRegion root).Contains p) :
    let sp := t.regs.get .rsp
    let sig := t.regs.get .r12
    let m := storeVector (storeVector t.mem (sp + 480#64) (t.readMem128 sig))
      (sp + 496#64) (t.readMem128 (sig + 16#64))
    m.read p = t.mem.read p := by
  have shared := c.key.hold p key
  have noalias : ¬(frame root).Contains p :=
    fun hit => c.frameInput.separate p shared (c.frameInput.own p hit)
  dsimp only
  rw [storeVector_outside, storeVector_outside]
  · rintro ⟨j, n, eq⟩
    exact noalias (eq.symm ▸ write_inside c cursor 480 (by decide) j n)
  · rintro ⟨j, n, eq⟩
    exact noalias (eq.symm ▸ write_inside c cursor 496 (by decide) j n)

private theorem offsets_apart (a : Val) {i j : Nat}
    (li : i < 616) (lj : j < 616) (different : i ≠ j) :
    a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
  intro same
  have cancel : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by bv_omega
  have eq := congrArg BitVec.toNat cancel
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : j < 2^64)] at eq
  exact different eq

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3500000 in
attribute [local irreducible] signatureR in
theorem EntryInput.prefixBytes {profile base scope root t seen}
    (c : EntryInput profile base scope root) (cursor : Cursor base root scope seen t VectorBlock.prefix.offset) :
    ∀ i : Fin 64, (vectorRun VectorBlock.prefix.code t).mem.read
      (t.regs.get .rsp + 480#64 + BitVec.ofNat 64 i.val) = (hashPrefix root)[i.val]!.toBitVec := by
  intro i
  let sp := t.regs.get .rsp
  let r := t.regs.get .r12
  let a := t.regs.get .rbx
  let sig := storeVector (storeVector t.mem (sp + 480#64) (t.readMem128 r))
    (sp + 496#64) (t.readMem128 (r + 16#64))
  let tmp : Cpu := {t with mem := sig}
  have fp : sp + 480#64 + 16#64 = sp + 496#64 := by rw [BitVec.add_assoc]; rfl
  have ap : sp + 512#64 + 16#64 = sp + 528#64 := by rw [BitVec.add_assoc]; rfl
  have ih := i.isLt
  have value := prefix_mem t
  change (vectorRun VectorBlock.prefix.code t).mem = _ at value
  rw [value]
  change (storeVector (storeVector sig (sp + 512#64) (tmp.readMem128 a))
    (sp + 528#64) (tmp.readMem128 (a + 16#64))).read
      (sp + 480#64 + BitVec.ofNat 64 i.val) = _
  by_cases low : i.val < 32
  · have keep (off : Nat) (h : off = 512 ∨ off = 528) :
        ¬∃ (j : Nat), j < 16 ∧ sp + 480#64 + BitVec.ofNat 64 i.val = sp + BitVec.ofNat 64 off + BitVec.ofNat 64 j := by
      rintro ⟨j, fit, eq⟩
      apply offsets_apart sp (i := (480 + i.val : Nat)) (j := (off+j : Nat)) (by omega) (by omega) (by omega)
      simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using eq
    rw [storeVector_outside _ _ _ _ (keep 528 (.inr rfl)),
      storeVector_outside _ _ _ _ (keep 512 (.inl rfl))]
    change sig.read _ = _
    have bytes := copyBytes (s := t) (m := t.mem) (src := r) (dst := sp + 480#64) ⟨i.val, low⟩
    rw [fp] at bytes
    rw [bytes]
    change t.mem.read (t.regs.get .r12 + BitVec.ofNat 64 i.val) = _
    rw [← field_byte t _ ⟨i.val, low⟩]
    have field := c.sigLow cursor.replay cursor.regs
    change (fieldAt t _)[i.val].toBitVec = _
    rw [field]
    rw [prefix_at root i, Vector.getElem_append_left low]
  · let j : Fin 32 := ⟨i.val - 32, by omega⟩
    have addr : sp + 480#64 + BitVec.ofNat 64 i.val = sp + 512#64 + BitVec.ofNat 64 j.val := by
      have eq : i.val = 32 + (i.val - 32) := by omega
      change sp + 480#64 + BitVec.ofNat 64 i.val = sp + 512#64 + BitVec.ofNat 64 (i.val-32)
      conv_lhs => rw [eq, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc sp]
      rfl
    rw [addr]
    have bytes := copyBytes (s := tmp) (m := sig) (src := a) (dst := sp + 512#64) j
    rw [ap] at bytes
    rw [bytes]
    change sig.read (t.regs.get .rbx + BitVec.ofNat 64 j.val) = _
    rw [cursor.regs.key]
    have key := caller_region_contains_offset (keyRegion root) c.key.valid j.val j.isLt
    have same : sig.read (root.regs.get .rdi + BitVec.ofNat 64 j.val) =
        t.mem.read (root.regs.get .rdi + BitVec.ofNat 64 j.val) := prefix_same_key c cursor key
    rw [same]
    have held : t.mem.read (root.regs.get .rdi + BitVec.ofNat 64 j.val) =
        root.mem.read (root.regs.get .rdi + BitVec.ofNat 64 j.val) :=
      cursor.replay.frame _ (c.frameInput.separate _ (c.key.hold _ key))
    rw [held]
    have pkByte := field_byte root (root.regs.get .rdi) j
    have input : inputBytes root = fieldAt root (root.regs.get .rdi) := by rfl
    rw [← input] at pkByte
    rw [← pkByte, prefix_at root i, Vector.getElem_append_right ih (by omega : 32 ≤ i.val)]

end Crypto.Ed25519.Verify.X86_64
