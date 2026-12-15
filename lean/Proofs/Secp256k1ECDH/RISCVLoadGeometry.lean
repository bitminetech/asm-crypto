import Proofs.Secp256k1ECDH.RISCVLoadInputs

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.RISCV64 (Readable Writable)

open Crypto.RISCV64 (Access)
theorem retain_read {base : Addr} {s t : CPU} {events} (run : Replay (imagesAt base) s events t)
    {r : Region} (h : Crypto.Secp256k1.ModPow.RISCV64.Readable s.mem r) :
    Crypto.Secp256k1.ModPow.RISCV64.Readable t.mem r := by
  refine ⟨h.extent, h.aligned, fun p hit => ?_⟩
  have a : (Access.read p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using h.bytes p hit
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using run.keeps_access _ a

theorem retain_write {base : Addr} {s t : CPU} {events} (run : Replay (imagesAt base) s events t)
    {r : Region} (h : Crypto.Secp256k1.ModPow.RISCV64.Writable s.mem r) :
    Crypto.Secp256k1.ModPow.RISCV64.Writable t.mem r := by
  refine ⟨h.extent, h.aligned, fun p hit => ?_⟩
  have a : (Access.write p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using h.bytes p hit
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using run.keeps_access _ a

theorem LiftRequirements.read_window {base : BitVec 64} {s : CPU} (c : LiftRequirements base s) {u : CPU} {tr}
    (path : Replay (imagesAt base) s tr u)
    (off len : Nat) (aligned : (BitVec.ofNat 64 off).toNat % 8 = 0) (fits : off + len ≤ (stackBuffer s).bytes) :
    Readable u.mem (regionSlice (stackBuffer s) off len) := by
  have inside := regionSlice_inside _ _ _ c.stackRead.extent fits
  have valid := regionSlice_valid _ _ _ c.stackRead.extent fits
  apply retain_read path
  exact ⟨valid,Crypto.Poly1305.RISCV64.aligned_add _ _ c.stackRead.aligned aligned,
    fun p h => c.stackRead.bytes p (inside p h)⟩

theorem LiftRequirements.write_window {base : BitVec 64} {s : CPU} (c : LiftRequirements base s) {u : CPU} {tr}
    (path : Replay (imagesAt base) s tr u)
    (off len : Nat) (aligned : (BitVec.ofNat 64 off).toNat % 8 = 0) (fits : off + len ≤ (stackBuffer s).bytes) :
    Writable u.mem (regionSlice (stackBuffer s) off len) := by
  have inside := regionSlice_inside _ _ _ c.stackWrite.extent fits
  have valid := regionSlice_valid _ _ _ c.stackWrite.extent fits
  apply retain_write path
  exact ⟨valid,Crypto.Poly1305.RISCV64.aligned_add _ _ c.stackWrite.aligned aligned,
    fun p h => c.stackWrite.bytes p (inside p h)⟩

def sameOutside (s u : CPU) : Prop :=
  ∀ p, ¬(stackBuffer s).Contains p → u.mem.cells p = s.mem.cells p

theorem LoadStarted.lift_geometry {base : BitVec 64} {s u : CPU} (e : LoadStarted base s u) :
    LiftX.RISCV64.stackBuffer u = regionSlice (stackBuffer s) 448 544 ∧
    LiftX.RISCV64.inputBuffer u = inputBuffer s ∧
    LiftX.RISCV64.outputBuffer u = projective s := by
  have stack := e.sp
  refine ⟨?_,?_,?_⟩
  · unfold LiftX.RISCV64.stackBuffer stackBuffer frame
    rw [stack,stackRegion_slice _ _ _ _ (by decide)]
    unfold stackRegion
    rw [BitVec.sub_sub]
    rfl
  · unfold LiftX.RISCV64.inputBuffer
    rw [e.peer]; rfl
  · unfold LiftX.RISCV64.outputBuffer
    rw [e.target,← projective_base]; rfl


end Crypto.Secp256k1.ECDH.RISCV64
