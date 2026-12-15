import Proofs.Secp256k1Decompress.ARMCalls
import Proofs.Secp256k1Decompress.ARMAccess

namespace Crypto.Secp256k1.Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)

theorem Invocation.read_window {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {tr}
    (path : LinkedExecution (imagesAt base) s tr u)
    (off len : Nat) (fits : off + len ≤ (stackBuffer s).bytes) :
    Readable u.mem (regionSlice (stackBuffer s) off len) := by
  have inside := regionSlice_inside _ _ _ c.stackRead.valid fits
  have valid := regionSlice_valid _ _ _ c.stackRead.valid fits
  apply retains_readable path _
  exact ⟨valid,fun p h => c.stackRead.read p (inside p h)⟩

theorem Invocation.write_window {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {tr}
    (path : LinkedExecution (imagesAt base) s tr u)
    (off len : Nat) (fits : off + len ≤ (stackBuffer s).bytes) :
    Writable u.mem (regionSlice (stackBuffer s) off len) := by
  have inside := regionSlice_inside _ _ _ c.stackWrite.valid fits
  have valid := regionSlice_valid _ _ _ c.stackWrite.valid fits
  apply retains_writable path _
  exact ⟨valid,fun p h => c.stackWrite.write p (inside p h)⟩

def sameOutside (s u : State) : Prop :=
  ∀ p, ¬(stackBuffer s).Contains p → u.mem.cells p = s.mem.cells p

structure Ready (affine : Bool) (base : BitVec 64) (s u : State) : Prop where
  pc : u.pc = if affine then affineBase base else liftBase base
  stack : u.sp = (localsArea s).base
  first : u.readReg64 .x0 = if affine then (projective s).base else (inputBuffer s).base
  result : u.readReg64 .x1 = if affine then (coordinatesArea s).base else (projective s).base
  destination : u.readReg64 .x20 = (outputBuffer s).base
  link : u.readReg64 .lr = base + (if affine then 68#64 else 52#64)
  frame : sameOutside s u
  live : u.status = .Running

theorem Ready.lift_geometry {base : BitVec 64} {s u : State} (e : Ready false base s u) :
    LiftX.ARM64.stackBuffer u = regionSlice (stackBuffer s) 0 480 ∧
    LiftX.ARM64.inputBuffer u = inputBuffer s ∧
    LiftX.ARM64.outputBuffer u = projective s := by
  have stack := e.stack
  rw [local_base] at stack
  refine ⟨?_,?_,?_⟩
  · unfold LiftX.ARM64.stackBuffer stackBuffer
    rw [stack,stackRegion_slice _ _ _ _ (by decide)]
    unfold stackRegion
    rw [BitVec.sub_sub]
    rfl
  · unfold LiftX.ARM64.inputBuffer
    rw [e.first]; rfl
  · unfold LiftX.ARM64.outputBuffer
    rw [e.result]; rfl

theorem Ready.affine_geometry {base : BitVec 64} {s u : State} (e : Ready true base s u) :
    PointAffine.ARM64.stackBuffer u = regionSlice (stackBuffer s) 144 336 ∧
    PointAffine.ARM64.inputBuffer u = projective s ∧
    PointAffine.ARM64.outputBuffer u = coordinatesArea s := by
  have stack := e.stack
  rw [local_base] at stack
  refine ⟨?_,?_,?_⟩
  · unfold PointAffine.ARM64.stackBuffer stackBuffer
    rw [stack,stackRegion_slice _ _ _ _ (by decide)]
    unfold stackRegion
    rw [BitVec.sub_sub]
    rfl
  · unfold PointAffine.ARM64.inputBuffer
    rw [e.first]; rfl
  · unfold PointAffine.ARM64.outputBuffer
    rw [e.result]; rfl

end Crypto.Secp256k1.Decompress.ARM64
