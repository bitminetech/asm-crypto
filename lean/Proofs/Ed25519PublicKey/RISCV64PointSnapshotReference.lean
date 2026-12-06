import Proofs.Ed25519PublicKey.RISCV64PointFieldResult
import Proofs.Ed25519PublicKey.RISCV64PointSnapshot

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.X25519.Add.RISCV64 (memoryWords)

private theorem snapshot_bytes (s : CPU) (source : Reg) (temp : source ≠ 5#5) (off : Nat)
    (away : SnapshotDisjoint s source off) (coord : Fin 4) :
    fieldAt (execute (snapshotCode source off 16) s) (snapshotBase s off + BitVec.ofNat 64 (32 * coord.val)) =
      fieldAt s (s.reg source + BitVec.ofNat 64 (32 * coord.val)) := by
  let out := execute (snapshotCode source off 16) s
  let dst := snapshotBase s off
  let src := s.reg source
  have limb (j : Fin 4) :
      out.mem.read64 (dst + BitVec.ofNat 64 (32 * coord.val) + BitVec.ofNat 64 (8 * j.val)) =
       s.mem.read64 (src + BitVec.ofNat 64 (32 * coord.val) + BitVec.ofNat 64 (8 * j.val)) := by
    let index : Fin 16 := ⟨4 * coord.val + j.val, by have := coord.isLt; have := j.isLt; omega⟩
    have word := snapshot_words s source temp off away index
    have offset (p : Addr) :
        p + BitVec.ofNat 64 (32 * coord.val) + BitVec.ofNat 64 (8 * j.val) =
          p + BitVec.ofNat 64 (8 * index.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      dsimp [index]
      omega
    rw [offset dst, offset src]
    exact word
  have w0 : out.mem.read64 (dst + BitVec.ofNat 64 (32 * coord.val)) =
      s.mem.read64 (src + BitVec.ofNat 64 (32 * coord.val)) := by
    simpa using limb ⟨0, by decide⟩
  have w1 : out.mem.read64 (dst + BitVec.ofNat 64 (32 * coord.val) + 8) =
      s.mem.read64 (src + BitVec.ofNat 64 (32 * coord.val) + 8) := limb ⟨1, by decide⟩
  have w2 : out.mem.read64 (dst + BitVec.ofNat 64 (32 * coord.val) + 16) =
      s.mem.read64 (src + BitVec.ofNat 64 (32 * coord.val) + 16) := limb ⟨2, by decide⟩
  have w3 : out.mem.read64 (dst + BitVec.ofNat 64 (32 * coord.val) + 24) =
      s.mem.read64 (src + BitVec.ofNat 64 (32 * coord.val) + 24) := limb ⟨3, by decide⟩
  change fieldAt out (dst + BitVec.ofNat 64 (32 * coord.val)) = _
  simp only [fieldAt, memoryWords, w0, w1, w2, w3]
  rfl

attribute [local irreducible] fieldAt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem snapshot_reference (s : CPU) (source : Reg) (temp : source ≠ 5#5) (off : Nat)
    (away : SnapshotDisjoint s source off) :
    pointAt (execute (snapshotCode source off 16) s) (snapshotBase s off) = pointAt s (s.reg source) := by
  let out := execute (snapshotCode source off 16) s
  let dst := snapshotBase s off
  let src := s.reg source
  have x : fieldAt out dst = fieldAt s src := by
    have h := snapshot_bytes s source temp off away ⟨0, by decide⟩
    change fieldAt out (dst + 0#64) = fieldAt s (src + 0#64) at h
    simpa only [BitVec.add_zero] using h
  have y : fieldAt out (dst + 32#64) = fieldAt s (src + 32#64) :=
    snapshot_bytes s source temp off away ⟨1, by decide⟩
  have z : fieldAt out (dst + 64#64) = fieldAt s (src + 64#64) :=
    snapshot_bytes s source temp off away ⟨2, by decide⟩
  have t : fieldAt out (dst + 96#64) = fieldAt s (src + 96#64) :=
    snapshot_bytes s source temp off away ⟨3, by decide⟩
  change pointAt out dst = pointAt s src
  simp only [pointAt, x, y, z, t]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pointAt_agrees (s t : CPU) (base : Addr) (same : ∀ j : Fin 128,
    t.mem.cells (base + BitVec.ofNat 64 j.val) = s.mem.cells (base + BitVec.ofNat 64 j.val)) :
    pointAt t base = pointAt s base := by
  have slice (k : Nat) (fit : k + 32 ≤ 128) :
      fieldAt t (base + BitVec.ofNat 64 k) = fieldAt s (base + BitVec.ofNat 64 k) := by
    apply fieldAt_agrees
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same ⟨k + j.val, by have := j.isLt; omega⟩
  have x : fieldAt t base = fieldAt s base := by
    have h := slice 0 (by decide)
    change fieldAt t (base + 0#64) = fieldAt s (base + 0#64) at h
    simpa only [BitVec.add_zero] using h
  have y : fieldAt t (base + 32#64) = fieldAt s (base + 32#64) := slice 32 (by decide)
  have z : fieldAt t (base + 64#64) = fieldAt s (base + 64#64) := slice 64 (by decide)
  have w : fieldAt t (base + 96#64) = fieldAt s (base + 96#64) := slice 96 (by decide)
  simp only [pointAt, x, y, z, w]

end Crypto.Ed25519.PublicKey.RISCV64
