import Proofs.Secp256k1Decompress.RISCVCalls

namespace Crypto.Secp256k1.Decompress.RISCV64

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

theorem Invocation.read_window {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {tr}
    (path : Replay (imagesAt base) s tr u)
    (off len : Nat) (aligned : (BitVec.ofNat 64 off).toNat % 8 = 0) (fits : off + len ≤ (stackBuffer s).bytes) :
    Readable u.mem (regionSlice (stackBuffer s) off len) := by
  have inside := regionSlice_inside _ _ _ c.stackRead.extent fits
  have valid := regionSlice_valid _ _ _ c.stackRead.extent fits
  apply retain_read path
  exact ⟨valid,Crypto.Poly1305.RISCV64.aligned_add _ _ c.stackRead.aligned aligned,
    fun p h => c.stackRead.bytes p (inside p h)⟩

theorem Invocation.write_window {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {tr}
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

structure Ready (affine : Bool) (base : BitVec 64) (s u : CPU) : Prop where
  pc : u.pc = if affine then affineBase base else liftBase base
  stack : u.reg 2 = (localsArea s).base
  first : u.reg 10 = if affine then (projective s).base else (inputBuffer s).base
  result : u.reg 11 = if affine then (coordinatesArea s).base else (projective s).base
  destination : u.reg 18 = (outputBuffer s).base
  link : u.reg 1 = base + (if affine then 52#64 else 40#64)
  frame : sameOutside s u

theorem Ready.lift_geometry {base : BitVec 64} {s u : CPU} (e : Ready false base s u) :
    LiftX.RISCV64.stackBuffer u = regionSlice (stackBuffer s) 0 544 ∧
    LiftX.RISCV64.inputBuffer u = inputBuffer s ∧
    LiftX.RISCV64.outputBuffer u = projective s := by
  have stack := e.stack
  rw [local_base] at stack
  refine ⟨?_,?_,?_⟩
  · unfold LiftX.RISCV64.stackBuffer stackBuffer
    rw [stack,stackRegion_slice _ _ _ _ (by decide)]
    unfold stackRegion
    rw [BitVec.sub_sub]
    rfl
  · unfold LiftX.RISCV64.inputBuffer
    rw [e.first]; rfl
  · unfold LiftX.RISCV64.outputBuffer
    rw [e.result]; rfl

theorem Ready.affine_geometry {base : BitVec 64} {s u : CPU} (e : Ready true base s u) :
    PointAffine.RISCV64.stackBuffer u = regionSlice (stackBuffer s) 144 400 ∧
    PointAffine.RISCV64.inputBuffer u = projective s ∧
    PointAffine.RISCV64.outputBuffer u = coordinatesArea s := by
  have stack := e.stack
  rw [local_base] at stack
  refine ⟨?_,?_,?_⟩
  · unfold PointAffine.RISCV64.stackBuffer stackBuffer
    rw [stack,stackRegion_slice _ _ _ _ (by decide)]
    unfold stackRegion
    rw [BitVec.sub_sub]
    rfl
  · unfold PointAffine.RISCV64.inputBuffer
    rw [e.first]; rfl
  · unfold PointAffine.RISCV64.outputBuffer
    rw [e.result]; rfl

end Crypto.Secp256k1.Decompress.RISCV64
