import Proofs.Ed25519PublicKey.RISCV64PointFieldResult
import Proofs.Ed25519PublicKey.RISCV64PointSelectLoop

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.SHA512Block.RISCV64 (wordOffset)

private theorem fieldAt_words (s t : CPU) (p q : Addr)
    (same : ∀ i : Fin 4, t.mem.read64 (q + wordOffset i.val) = s.mem.read64 (p + wordOffset i.val)) :
    fieldAt t q = fieldAt s p := by
  have a := same ⟨0, by decide⟩
  change t.mem.read64 (q + 0#64) = s.mem.read64 (p + 0#64) at a
  rw [BitVec.add_zero, BitVec.add_zero] at a
  have b : t.mem.read64 (q + 8) = s.mem.read64 (p + 8) := same ⟨1, by decide⟩
  have c : t.mem.read64 (q + 16) = s.mem.read64 (p + 16) := same ⟨2, by decide⟩
  have d : t.mem.read64 (q + 24) = s.mem.read64 (p + 24) := same ⟨3, by decide⟩
  simp only [fieldAt, memoryWords, a, b, c, d]

attribute [local irreducible] fieldAt

set_option maxRecDepth 8192 in
theorem pointAt_words (s t : CPU) (p q : Addr)
    (same : ∀ i : Fin 16, t.mem.read64 (q + wordOffset i.val) = s.mem.read64 (p + wordOffset i.val)) :
    pointAt t q = pointAt s p := by
  have coord (i : Fin 4) : fieldAt t (q + BitVec.ofNat 64 (32 * i.val)) =
      fieldAt s (p + BitVec.ofNat 64 (32 * i.val)) := by
    apply fieldAt_words
    intro j
    let k : Fin 16 := ⟨4 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
    have address (base : Addr) : base + BitVec.ofNat 64 (32 * i.val) + wordOffset j.val =
        base + wordOffset k.val := by
      rw [BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add, wordOffset]
      congr 2
      dsimp [k]
      omega
    rw [address q, address p]
    exact same k
  have x := coord ⟨0, by decide⟩
  change fieldAt t (q + 0#64) = fieldAt s (p + 0#64) at x
  rw [BitVec.add_zero, BitVec.add_zero] at x
  have y : fieldAt t (q + 32#64) = fieldAt s (p + 32#64) := coord ⟨1, by decide⟩
  have z : fieldAt t (q + 64#64) = fieldAt s (p + 64#64) := coord ⟨2, by decide⟩
  have w : fieldAt t (q + 96#64) = fieldAt s (p + 96#64) := coord ⟨3, by decide⟩
  simp only [pointAt, x, y, z, w]

set_option maxRecDepth 8192 in
theorem pointSelect_reference (s : CPU) (bit : Bool) (mask : s.reg 6#5 = if bit then -1#64 else 0#64)
    (limit : s.reg 28#5 = s.reg 7#5 + 128#64) (valid : (s.reg 7#5).toNat + 128 < 2^64) :
    pointAt (selectLoop s 16) (s.reg 7#5) =
      if bit then pointAt s (s.reg 7#5 + 128#64) else pointAt s (s.reg 7#5) := by
  cases bit
  · simp only [Bool.false_eq_true, if_false]
    apply pointAt_words
    intro i
    exact selectLoop_output s false mask limit valid i
  · simp only [if_true]
    apply pointAt_words
    intro i
    have wrote := selectLoop_output s true mask limit valid i
    change (selectLoop s 16).mem.read64 (s.reg 7#5 + wordOffset i.val) =
      s.mem.read64 ((s.reg 7#5 + wordOffset i.val) + 128#64) at wrote
    rw [wrote, BitVec.add_assoc, BitVec.add_comm (wordOffset i.val), ← BitVec.add_assoc]

end Crypto.Ed25519.PublicKey.RISCV64
