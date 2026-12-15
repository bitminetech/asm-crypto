import Proofs.Secp256k1Decompress.X86Calls

namespace Crypto.Secp256k1.Decompress.X86_64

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

theorem Invocation.read_window {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s)
    (off len : Nat) (fits : off + len ≤ (stackBuffer s).bytes) :
    Readable (regionSlice (stackBuffer s) off len) a := by
  have inside := regionSlice_inside _ _ _ c.stackRead.extent fits
  have valid := regionSlice_valid _ _ _ c.stackRead.extent fits
  exact ⟨valid,fun p h => c.stackRead.read p (inside p h)⟩

theorem Invocation.write_window {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s)
    (off len : Nat) (fits : off + len ≤ (stackBuffer s).bytes) :
    Writable (regionSlice (stackBuffer s) off len) a := by
  have inside := regionSlice_inside _ _ _ c.stackWrite.extent fits
  have valid := regionSlice_valid _ _ _ c.stackWrite.extent fits
  exact ⟨valid,fun p h => c.stackWrite.write p (inside p h)⟩

def sameOutside (s u : Cpu) : Prop :=
  ∀ p, ¬(stackBuffer s).Contains p → (byteView u.mem).cells p = (byteView s.mem).cells p

structure Ready (affine : Bool) (base : BitVec 64) (s u : Cpu) : Prop where
  pc : u.rip = if affine then affineBase base else liftBase base
  stack : u.regs.get .rsp = (localsArea s).base - 8#64
  first : u.regs.get .rdi = if affine then (projective s).base else (inputBuffer s).base
  result : u.regs.get .rsi = if affine then (coordinatesArea s).base else (projective s).base
  destination : u.regs.get .rbp = (outputBuffer s).base
  link : u.mem.readSize .q (u.regs.get .rsp) = base + (if affine then 56#64 else 34#64)
  frame : sameOutside s u
  live : u.ms = none

theorem Ready.lift_geometry {base : BitVec 64} {s u : Cpu} (e : Ready false base s u) :
    LiftX.X86_64.stackBuffer u = regionSlice (stackBuffer s) 0 464 ∧
    LiftX.X86_64.inputBuffer u = inputBuffer s ∧
    LiftX.X86_64.outputBuffer u = projective s ∧
    LiftX.X86_64.returnBuffer u = returnSlot s := by
  have stack := e.stack
  rw [local_base] at stack
  rw [BitVec.sub_sub] at stack
  refine ⟨?_,?_,?_,?_⟩
  · unfold LiftX.X86_64.stackBuffer stackBuffer
    rw [stack,stackRegion_slice _ _ _ _ (by decide)]
    unfold stackRegion
    rw [BitVec.sub_sub]
    rfl
  · unfold LiftX.X86_64.inputBuffer
    rw [e.first]; rfl
  · unfold LiftX.X86_64.outputBuffer
    rw [e.result]; rfl
  · unfold LiftX.X86_64.returnBuffer returnSlot stackBuffer
    rw [stack,stackRegion_slice _ _ _ _ (by decide)]
    rfl

theorem Ready.affine_geometry {base : BitVec 64} {s u : Cpu} (e : Ready true base s u) :
    PointAffine.X86_64.stackBuffer u = regionSlice (stackBuffer s) 128 336 ∧
    PointAffine.X86_64.inputBuffer u = projective s ∧
    PointAffine.X86_64.outputBuffer u = coordinatesArea s ∧
    PointAffine.X86_64.returnBuffer u = returnSlot s := by
  have stack := e.stack
  rw [local_base] at stack
  rw [BitVec.sub_sub] at stack
  refine ⟨?_,?_,?_,?_⟩
  · unfold PointAffine.X86_64.stackBuffer stackBuffer
    rw [stack,stackRegion_slice _ _ _ _ (by decide)]
    unfold stackRegion
    rw [BitVec.sub_sub]
    rfl
  · unfold PointAffine.X86_64.inputBuffer
    rw [e.first]; rfl
  · unfold PointAffine.X86_64.outputBuffer
    rw [e.result]; rfl
  · unfold PointAffine.X86_64.returnBuffer returnSlot stackBuffer
    rw [stack,stackRegion_slice _ _ _ _ (by decide)]
    rfl

end Crypto.Secp256k1.Decompress.X86_64
