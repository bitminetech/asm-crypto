import Proofs.Ed25519PublicKey.X86PointSnapshotTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.X86_64 (memoryWords)

theorem fieldAt_fourWords (s t : Cpu) (p q : Val)
    (a : s.mem.readSize .q p = t.mem.readSize .q q)
    (b : s.mem.readSize .q (p + 8#64) = t.mem.readSize .q (q + 8#64))
    (c : s.mem.readSize .q (p + 16#64) = t.mem.readSize .q (q + 16#64))
    (d : s.mem.readSize .q (p + 24#64) = t.mem.readSize .q (q + 24#64)) :
    fieldAt s p = fieldAt t q := by
  have same :
      (⟨s.mem.readSize .q p, s.mem.readSize .q (p + 8#64),
        s.mem.readSize .q (p + 16#64), s.mem.readSize .q (p + 24#64)⟩ : Words) =
      ⟨t.mem.readSize .q q, t.mem.readSize .q (q + 8#64),
        t.mem.readSize .q (q + 16#64), t.mem.readSize .q (q + 24#64)⟩ := by rw [a, b, c, d]
  exact congrArg Words.bytes same

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem pointAt_wordEquality {s t : Cpu} {p q : Val}
    (words : ∀ j : Fin 16,
      s.mem.readSize .q (p + BitVec.ofNat 64 (8 * j.val)) =
        t.mem.readSize .q (q + BitVec.ofNat 64 (8 * j.val))) :
    pointAt s p = pointAt t q := by
  have field (i : Fin 4) :
      fieldAt s (p + BitVec.ofNat 64 (32 * i.val)) = fieldAt t (q + BitVec.ofNat 64 (32 * i.val)) := by
    have read (j : Fin 4) :
        s.mem.readSize .q (p + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * j.val)) =
          t.mem.readSize .q (q + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * j.val)) := by
      rw [BitVec.add_assoc p, BitVec.add_assoc q, ← BitVec.ofNat_add, show 32 * i.val + 8 * j.val =
        8 * (4 * i.val + j.val) by omega]
      exact words ⟨4 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
    have zero : s.mem.readSize .q (p + BitVec.ofNat 64 (32 * i.val)) =
        t.mem.readSize .q (q + BitVec.ofNat 64 (32 * i.val)) := by
      have z := read ⟨0, by decide⟩
      change s.mem.readSize .q (p + BitVec.ofNat 64 (32 * i.val) + 0#64) =
        t.mem.readSize .q (q + BitVec.ofNat 64 (32 * i.val) + 0#64) at z
      simpa only [BitVec.add_zero] using z
    exact fieldAt_fourWords s t _ _ zero (read ⟨1, by decide⟩) (read ⟨2, by decide⟩) (read ⟨3, by decide⟩)
  have a : fieldAt s (p + 0#64) = fieldAt t (q + 0#64) := field ⟨0, by decide⟩
  have b : fieldAt s (p + 32#64) = fieldAt t (q + 32#64) := field ⟨1, by decide⟩
  have c : fieldAt s (p + 64#64) = fieldAt t (q + 64#64) := field ⟨2, by decide⟩
  have d : fieldAt s (p + 96#64) = fieldAt t (q + 96#64) := field ⟨3, by decide⟩
  have z : fieldAt s p = fieldAt t q := by
    rw [BitVec.add_zero, BitVec.add_zero] at a
    exact a
  have same :
      (⟨fieldAt s p, fieldAt s (p + 32#64), fieldAt s (p + 64#64), fieldAt s (p + 96#64)⟩ : PointWords) =
      ⟨fieldAt t q, fieldAt t (q + 32#64), fieldAt t (q + 64#64), fieldAt t (q + 96#64)⟩ := by
    rw [z, b, c, d]
  exact same

theorem snapshotPoint_copies (s : Cpu) (source : GPR) (offset : Nat) (live : s.ms = none)
    (unchanged : source ≠ .rax) (apart : SnapshotSourceDisjoint s source offset 16) :
    pointAt (run (snapshotWords source offset 16) s) (s.regs.get .rsp + BitVec.ofNat 64 offset) =
      pointAt s (s.regs.get source) := by
  exact pointAt_wordEquality
    (fun i => snapshotWords_word s source offset 16 live unchanged apart (by decide) i)

open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem pointAt_byteEquality {s t : Cpu} (p : Val)
    (bytes : ∀ j < 128, s.mem.read (p + BitVec.ofNat 64 j) = t.mem.read (p + BitVec.ofNat 64 j)) :
    pointAt s p = pointAt t p := by
  apply pointAt_wordEquality
  intro i
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact congrArg (fun value : BitVec 8 => some (none, value))
    (bytes (8 * i.val + j.val) (by have := i.isLt; have := j.isLt; omega))

end Crypto.Ed25519.PublicKey.X86_64
