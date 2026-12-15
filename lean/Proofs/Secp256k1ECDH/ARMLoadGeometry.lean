import Proofs.Secp256k1ECDH.ARMLoadInputs
import Proofs.Secp256k1ECDH.ARMLoadAccess

namespace Crypto.Secp256k1.ECDH.ARM64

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

theorem LiftRequirements.read_window {base : BitVec 64} {s : State} (c : LiftRequirements base s) {u : State} {tr}
    (path : LinkedExecution (imagesAt base) s tr u)
    (off len : Nat) (fits : off + len ≤ (stackBuffer s).bytes) :
    Readable u.mem (regionSlice (stackBuffer s) off len) := by
  have inside := regionSlice_inside _ _ _ c.stackRead.valid fits
  have valid := regionSlice_valid _ _ _ c.stackRead.valid fits
  apply retains_readable path _
  exact ⟨valid,fun p h => c.stackRead.read p (inside p h)⟩

theorem LiftRequirements.write_window {base : BitVec 64} {s : State} (c : LiftRequirements base s) {u : State} {tr}
    (path : LinkedExecution (imagesAt base) s tr u)
    (off len : Nat) (fits : off + len ≤ (stackBuffer s).bytes) :
    Writable u.mem (regionSlice (stackBuffer s) off len) := by
  have inside := regionSlice_inside _ _ _ c.stackWrite.valid fits
  have valid := regionSlice_valid _ _ _ c.stackWrite.valid fits
  apply retains_writable path _
  exact ⟨valid,fun p h => c.stackWrite.write p (inside p h)⟩

def sameOutside (s u : State) : Prop :=
  ∀ p, ¬(stackBuffer s).Contains p → u.mem.cells p = s.mem.cells p

theorem LoadStarted.lift_geometry {base : BitVec 64} {s u : State} (e : LoadStarted base s u) :
    LiftX.ARM64.stackBuffer u = regionSlice (stackBuffer s) 448 480 ∧
    LiftX.ARM64.inputBuffer u = inputBuffer s ∧
    LiftX.ARM64.outputBuffer u = projective s := by
  have stack := e.stack
  refine ⟨?_,?_,?_⟩
  · unfold LiftX.ARM64.stackBuffer stackBuffer frame
    rw [stack,stackRegion_slice _ _ _ _ (by decide)]
    unfold stackRegion
    rw [BitVec.sub_sub]
    rfl
  · unfold LiftX.ARM64.inputBuffer
    rw [e.peer]; rfl
  · unfold LiftX.ARM64.outputBuffer
    rw [e.target,← projective_base]; rfl


end Crypto.Secp256k1.ECDH.ARM64
