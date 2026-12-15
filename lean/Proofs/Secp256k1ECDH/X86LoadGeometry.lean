import Proofs.Secp256k1ECDH.X86LoadInputs

namespace Crypto.Secp256k1.ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.X86_64 (Readable Writable)

theorem read_view (m : Mem) (p : Val) : readLimbs m p =
    Crypto.P256.ModAdd.ARM64.readLimbs (byteView m) p := by
  simp only [readLimbs, Crypto.P256.ModAdd.ARM64.readLimbs, byteView_read64]

theorem LiftRequirements.read_window {base : BitVec 64} {a : Authority} {s : Cpu} (c : LiftRequirements base a s)
    (off len : Nat) (fits : off + len ≤ (stackBuffer s).bytes) :
    Readable (regionSlice (stackBuffer s) off len) a := by
  have inside := regionSlice_inside _ _ _ c.stackRead.extent fits
  have valid := regionSlice_valid _ _ _ c.stackRead.extent fits
  exact ⟨valid,fun p h => c.stackRead.read p (inside p h)⟩

theorem LiftRequirements.write_window {base : BitVec 64} {a : Authority} {s : Cpu} (c : LiftRequirements base a s)
    (off len : Nat) (fits : off + len ≤ (stackBuffer s).bytes) :
    Writable (regionSlice (stackBuffer s) off len) a := by
  have inside := regionSlice_inside _ _ _ c.stackWrite.extent fits
  have valid := regionSlice_valid _ _ _ c.stackWrite.extent fits
  exact ⟨valid,fun p h => c.stackWrite.write p (inside p h)⟩

def sameOutside (s u : Cpu) : Prop :=
  ∀ p, ¬(stackBuffer s).Contains p → (byteView u.mem).cells p = (byteView s.mem).cells p

theorem LoadStarted.lift_geometry {base : BitVec 64} {s u : Cpu} (e : LoadStarted base s u) :
    LiftX.X86_64.stackBuffer u = regionSlice (stackBuffer s) 448 464 ∧
    LiftX.X86_64.inputBuffer u = inputBuffer s ∧
    LiftX.X86_64.outputBuffer u = projective s ∧
    LiftX.X86_64.returnBuffer u = liftSlot s := by
  have stack := e.stack
  refine ⟨?_,?_,?_,?_⟩
  · unfold LiftX.X86_64.stackBuffer stackBuffer frame
    rw [stack,stackRegion_slice _ _ _ _ (by decide)]
    unfold stackRegion
    rw [BitVec.sub_sub]
    rfl
  · unfold LiftX.X86_64.inputBuffer
    rw [e.peer]; rfl
  · unfold LiftX.X86_64.outputBuffer
    rw [e.target,← projective_base]; rfl
  · unfold LiftX.X86_64.returnBuffer liftSlot stackBuffer frame
    rw [stack,stackRegion_slice _ _ _ _ (by decide)]


end Crypto.Secp256k1.ECDH.X86_64
