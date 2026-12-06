import Proofs.Ed25519PublicKey.ARM64SnapshotSequence
import Proofs.Ed25519PublicKey.ARM64PointAddition

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.X25519.Add.ARM64 (readWords)

def snapshotSource (s : Arm64.State) (reg : Arm64.Reg) (i : Nat) : Word :=
  s.readReg64 reg + BitVec.ofNat 64 (32 * i)

def snapshotTarget (s : Arm64.State) (offset i : Nat) : Word :=
  s.readReg64 .x15 + BitVec.ofNat 64 (offset + 32 * i)

theorem snapshotOffset_normalized (offset : Nat) (fits : offset < 2^12) :
    (BitVec.ofNat 12 offset).zeroExtend 64 = BitVec.ofNat 64 offset := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 12 ≤ 64),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (by omega)]


theorem snapshotPrefix_argument {s : Arm64.State} {source : Arm64.Reg} {offset : Nat}
    (reg : source = .x1 ∨ source = .x2) (grant : SnapshotSequenceGrant s source offset)
    (r : Arm64.Reg) (argument : r = .x1 ∨ r = .x2) (n : Nat) (bound : n ≤ 4) :
    (snapshotPrefix s source offset n).readReg64 r = s.readReg64 r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    have prior := ih (by omega)
    have effect := snapshotCoordinate_effect (snapshotPrefix s source offset n) source
      (32 * n) (offset + 32 * n) reg (grant.each i)
    have keep : (snapshotPrefix s source offset (n + 1)).readReg64 r =
        (snapshotPrefix s source offset n).readReg64 r := by
      rcases argument with rfl | rfl
      · exact effect.left
      · exact effect.right
    exact keep.trans prior

theorem copyAsWords (s : Arm64.State) (source dest : Word) :
    copiedCoordinate s source dest =
      writeWords s.mem dest (fun j => s.mem.read64 (source + BitVec.ofNat 64 (8 * j))) 4 := by
  simp [copiedCoordinate, writeWords]

private theorem writtenCoord (s : Arm64.State) (source dest : Word) :
    readWords (copiedCoordinate s source dest) dest = readWords s.mem source := by
  have each (j : Fin 4) :
      (copiedCoordinate s source dest).read64 (dest + BitVec.ofNat 64 (8 * j.val)) =
        s.mem.read64 (source + BitVec.ofNat 64 (8 * j.val)) := by
    rw [copyAsWords]
    exact writeWords_word _ _ _ 4 j.val j.isLt (by decide)
  have zero : (copiedCoordinate s source dest).read64 dest = s.mem.read64 source := by simpa using each 0
  have one : (copiedCoordinate s source dest).read64 (dest + 8) = s.mem.read64 (source + 8) := each 1
  have two : (copiedCoordinate s source dest).read64 (dest + 16) = s.mem.read64 (source + 16) := each 2
  have three : (copiedCoordinate s source dest).read64 (dest + 24) = s.mem.read64 (source + 24) := each 3
  unfold readWords
  rw [zero, one, two, three]

theorem copiedCoordinate_byte (s : Arm64.State) (source dest : Word) (i : Fin 32) :
    (copiedCoordinate s source dest).read8 (dest + BitVec.ofNat 64 i.val) =
      s.mem.read8 (source + BitVec.ofNat 64 i.val) := by
  let lane := i.val / 8
  let inner : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have index : i.val = 8 * lane + inner.val := by
    unfold lane inner
    exact (Nat.div_add_mod _ _).symm
  have byteAt (p : Word) : p + BitVec.ofNat 64 i.val =
      p + BitVec.ofNat 64 (8 * lane) + BitVec.ofNat 64 inner.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← index]
  have word : (copiedCoordinate s source dest).read64 (dest + BitVec.ofNat 64 (8 * lane)) =
      s.mem.read64 (source + BitVec.ofNat 64 (8 * lane)) := by
    rw [copyAsWords]
    exact writeWords_word _ _ _ 4 lane (by unfold lane; have := i.isLt; omega) (by decide)
  rw [byteAt dest, byteAt source,
    ← Crypto.HMACSHA256.ARM64.read64_byte (copiedCoordinate s source dest) (dest + BitVec.ofNat 64 (8 * lane)) inner,
    ← Crypto.HMACSHA256.ARM64.read64_byte s.mem (source + BitVec.ofNat 64 (8 * lane)) inner, word]

private theorem readWords_of_cells (m n : Arm64.Memory) (p : Word)
    (same : ∀ j : Fin 32, m.cells (p + BitVec.ofNat 64 j.val) = n.cells (p + BitVec.ofNat 64 j.val)) :
    readWords m p = readWords n p := by
  have word (off : Nat) (bound : off ≤ 24) :
      m.read64 (p + BitVec.ofNat 64 off) = n.read64 (p + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same ⟨off + j.val, by have := j.isLt; omega⟩
  have zero : m.read64 p = n.read64 p := by simpa using word 0 (by decide)
  have one : m.read64 (p + 8) = n.read64 (p + 8) := word 8 (by decide)
  have two : m.read64 (p + 16) = n.read64 (p + 16) := word 16 (by decide)
  have three : m.read64 (p + 24) = n.read64 (p + 24) := word 24 (by decide)
  unfold readWords
  rw [zero, one, two, three]

theorem pointAt_of_cells (s t : Arm64.State) (base : Word)
    (same : ∀ j : Fin 128, s.mem.cells (base + BitVec.ofNat 64 j.val) =
      t.mem.cells (base + BitVec.ofNat 64 j.val)) : pointAt s base = pointAt t base := by
  have words (off : Nat) (fits : off ≤ 96) : readWords s.mem (base + BitVec.ofNat 64 off) =
      readWords t.mem (base + BitVec.ofNat 64 off) := by
    apply readWords_of_cells
    intro byte
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same ⟨off + byte.val, by have := byte.isLt; omega⟩
  have x : readWords s.mem base = readWords t.mem base := by simpa using words 0 (by decide)
  have y : readWords s.mem (base + 32) = readWords t.mem (base + 32) := words 32 (by decide)
  have z : readWords s.mem (base + 64) = readWords t.mem (base + 64) := words 64 (by decide)
  have w : readWords s.mem (base + 96) = readWords t.mem (base + 96) := words 96 (by decide)
  unfold pointAt fieldAt
  rw [x, y, z, w]

structure SnapshotSourceSeparate (s : Arm64.State) (source : Arm64.Reg) (offset : Nat) : Prop where
  disjoint : ∀ (i : Fin 4) (j : Fin 128), 32 ≤
    (s.readReg64 source + BitVec.ofNat 64 j.val - snapshotTarget s offset i.val).toNat

private theorem differentCoordinates (s : Arm64.State) (offset : Nat) (i j : Fin 4)
    (ordered : i.val < j.val) (byte : Fin 32) :
    32 ≤ (snapshotTarget s offset i.val + BitVec.ofNat 64 byte.val - snapshotTarget s offset j.val).toNat := by
  have address (n : Nat) : snapshotTarget s offset n = (s.readReg64 .x15 + BitVec.ofNat 64 offset) +
      BitVec.ofNat 64 (32 * n) := by rw [snapshotTarget, BitVec.ofNat_add, BitVec.add_assoc]
  rw [address, address, BitVec.add_assoc, ← BitVec.ofNat_add, shifted_delta]
  have table : ∀ (a b : Fin 4), a.val < b.val → ∀ c : Fin 32,
      32 ≤ (BitVec.ofNat 64 (32 * a.val + c.val) - BitVec.ofNat 64 (32 * b.val)).toNat := by decide +kernel
  exact table i j ordered byte

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem snapshotPrefix_reads (s : Arm64.State) (source : Arm64.Reg) (offset : Nat)
    (reg : source = .x1 ∨ source = .x2) (grant : SnapshotSequenceGrant s source offset)
    (apart : SnapshotSourceSeparate s source offset) (ends : offset + 128 ≤ 4096)
    (n : Nat) (bound : n ≤ 4) :
    (∀ j : Fin 128, (snapshotPrefix s source offset n).mem.cells (s.readReg64 source + BitVec.ofNat 64 j.val) =
      s.mem.cells (s.readReg64 source + BitVec.ofNat 64 j.val)) ∧
    (∀ i < n, readWords (snapshotPrefix s source offset n).mem (snapshotTarget s offset i) =
      readWords s.mem (snapshotSource s source i)) := by
  induction n with
  | zero => exact ⟨fun _ => rfl, fun i nope => (Nat.not_lt_zero i nope).elim⟩
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    let mid := snapshotPrefix s source offset n
    let out := snapshotPrefix s source offset (n + 1)
    have before := ih (by omega)
    have src : snapshotSrc mid source (32 * n) = snapshotSource s source n := by
      rw [snapshotSrc, snapshotPrefix_argument reg grant source reg n (by omega), snapshotOffset_normalized _ (by omega)]
      rfl
    have dst : snapshotDst mid (offset + 32 * n) = snapshotTarget s offset n := by
      rw [snapshotDst, show mid.readReg64 .x15 = _ from (snapshotPrefix_geometry s source offset reg grant n (by omega)).2.1,
        snapshotOffset_normalized _ (by omega)]
      rfl
    have step := snapshotCoordinate_effect mid source (32 * n) (offset + 32 * n) reg (grant.each i)
    have written : out.mem = copiedCoordinate mid (snapshotSource s source n) (snapshotTarget s offset n) := by
      rw [show out.mem = _ from step.memory, src, dst]
    have outside (p : Word) (safe : 32 ≤ (p - snapshotTarget s offset n).toNat) :
        out.mem.cells p = mid.mem.cells p := by
      rw [written, copyAsWords]
      exact writeWords_outside _ _ _ 4 p safe
    refine ⟨fun j => (outside _ (apart.disjoint i j)).trans (before.1 j), ?_⟩
    intro k fits
    by_cases current : k = n
    · subst k
      rw [written, writtenCoord]
      apply readWords_of_cells
      intro byte
      rw [snapshotSource, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact before.1 ⟨32 * n + byte.val, by have := byte.isLt; omega⟩
    · calc
        _ = readWords mid.mem (snapshotTarget s offset k) := by
          apply readWords_of_cells
          intro byte
          let j : Fin 4 := ⟨k, by omega⟩
          have earlier : j.val < i.val := by change k < n; omega
          exact outside _ (differentCoordinates s offset j i earlier byte)
        _ = _ := before.2 k (by omega)

set_option maxRecDepth 8192 in
theorem snapshotPrefix_point (s : Arm64.State) (source : Arm64.Reg) (offset : Nat)
    (reg : source = .x1 ∨ source = .x2) (grant : SnapshotSequenceGrant s source offset)
    (apart : SnapshotSourceSeparate s source offset) (ends : offset + 128 ≤ 4096) :
    pointAt (snapshotPrefix s source offset 4) (s.readReg64 .x15 + BitVec.ofNat 64 offset) =
      pointAt s (s.readReg64 source) := by
  let out := snapshotPrefix s source offset 4
  let base := s.readReg64 .x15 + BitVec.ofNat 64 offset
  have reads := (snapshotPrefix_reads s source offset reg grant apart ends 4 (by decide)).2
  have coordinate (i : Nat) (fits : i < 4) :
      fieldAt out (base + BitVec.ofNat 64 (32 * i)) =
        fieldAt s (s.readReg64 source + BitVec.ofNat 64 (32 * i)) := by
    have result := reads i fits
    rw [snapshotTarget, BitVec.ofNat_add, ← BitVec.add_assoc, snapshotSource] at result
    exact congrArg Crypto.X25519.Add.Words.bytes result
  have x : fieldAt out base = fieldAt s (s.readReg64 source) := by simpa using coordinate 0 (by decide)
  have y : fieldAt out (base + 32) = fieldAt s (s.readReg64 source + 32) := coordinate 1 (by decide)
  have z : fieldAt out (base + 64) = fieldAt s (s.readReg64 source + 64) := coordinate 2 (by decide)
  have t : fieldAt out (base + 96) = fieldAt s (s.readReg64 source + 96) := coordinate 3 (by decide)
  change pointAt out base = _
  simp only [pointAt, x, y, z, t]

theorem snapshotTarget_gap (s : Arm64.State) (offset i k : Nat) (byte : Fin 32)
    (first : i < 4) (second : k < 4) (earlier : i < k) :
    32 ≤ (snapshotTarget s offset i + BitVec.ofNat 64 byte.val - snapshotTarget s offset k).toNat :=
  differentCoordinates s offset ⟨i, first⟩ ⟨k, second⟩ earlier byte

end Crypto.Ed25519.PublicKey.ARM64
