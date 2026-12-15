import Proofs.Secp256k1ECDH.ARMMulInvocation
import Proofs.Secp256k1PointAffine.ARMResult

namespace Crypto.Secp256k1.ECDH.ARM64
open Crypto.Secp256k1.PublicKey (valid generator)

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint disjoint_subsets
  stackRegion stackRegion_aligned frame_base_end)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Poly1305.RISCV64 (aligned_add)

set_option maxRecDepth 25000
set_option maxHeartbeats 2200000

structure Placement (base : BitVec 64) (s : State) : Prop where
  stackAvailable : 1312 ≤ s.sp.toNat
  textAligned : base.toNat % 4 = 0
  tableAligned : (constants base).base.toNat % 8 = 0
  powerValid : (Crypto.Secp256k1.ModPow.ARM64.wrapperCode (PointAffine.ARM64.powerBase (affineBase base))).Valid
  productValid : (Crypto.Secp256k1.ModPow.ARM64.multiplierCode (PointAffine.ARM64.powerBase (affineBase base))).Valid
  framePower : (frame s).Disjoint (Crypto.Secp256k1.ModPow.ARM64.wrapperCode (PointAffine.ARM64.powerBase (affineBase base)))
  frameProduct : (frame s).Disjoint (Crypto.Secp256k1.ModPow.ARM64.multiplierCode (PointAffine.ARM64.powerBase (affineBase base)))

def affineEntered (s : State) := Child.affine.entered s

theorem mul_return_pc {base : BitVec 64} {s t : State} {k : Nat} {p : PointMul.Point}
    [Prefix s] (c : Entry base s) (yes : valid (inputValue s) = true)
    (result : PointMul.ARM64.Result (mulEntered s) t k p) : t.pc = base + 164#64 :=
  result.pc.trans (enter_mul c yes).link

theorem mul_return_stack {base : BitVec 64} {s t : State} {k : Nat} {p : PointMul.Point}
    [Prefix s] (c : Entry base s) (yes : valid (inputValue s) = true)
    (result : PointMul.ARM64.Result (mulEntered s) t k p) : t.sp = s.sp - 384#64 :=
  result.stack.trans ((enter_mul c yes).stack.trans (prepare_mul c yes).stack)

theorem mul_return_outside {base : BitVec 64} {s t : State} {k : Nat} {p : PointMul.Point}
    [Prefix s] (c : Entry base s) (yes : valid (inputValue s) = true) (result : PointMul.ARM64.Result (mulEntered s) t k p)
    (q : BitVec 64) (outside : ¬(frame s).Contains q) : t.mem.cells q = s.mem.cells q := by
  obtain ⟨fr, _, _, dst⟩ := child_regions c yes
  have frFit : 0 + 928 ≤ (frame s).bytes := by change 928 ≤ 1312; decide
  have dstFit : 1056 + 96 ≤ (frame s).bytes := by change 1152 ≤ 1312; decide
  have same := result.outside q
    (fun hit => outside (regionSlice_inside _ _ _ c.frameRead.valid frFit _ (fr ▸ hit)))
    (fun hit => outside (regionSlice_inside _ _ _ c.frameRead.valid dstFit _ (dst ▸ hit)))
  rw [same, (enter_mul c yes).memory]
  exact (prepared_memory c yes).outside q outside

theorem affine_regions {base : BitVec 64} {s t : State} {k : Nat} {p : PointMul.Point}
    [Prefix s] (c : Entry base s) (yes : valid (inputValue s) = true) (result : PointMul.ARM64.Result (mulEntered s) t k p) :
    PointAffine.ARM64.stackBuffer (affineEntered t) = regionSlice (frame s) 592 336 ∧
    PointAffine.ARM64.inputBuffer (affineEntered t) = regionSlice (frame s) 1056 96 ∧
    PointAffine.ARM64.outputBuffer (affineEntered t) = regionSlice (frame s) 1152 64 := by
  have pc := mul_return_pc c yes result
  have e := Child.affine.prepared pc
  have sp := mul_return_stack c yes result
  refine ⟨?_, congrArg (fun q => (⟨q,96⟩ : Region)) (e.first.trans (local_address sp 128)),
    congrArg (fun q => (⟨q,64⟩ : Region)) (e.output.trans (local_address sp 224))⟩
  unfold PointAffine.ARM64.stackBuffer frame regionSlice stackRegion
  have actual : (affineEntered t).sp = t.sp := e.stack
  rw [actual, sp]
  apply congrArg (fun q => (⟨q,336⟩ : Region))
  bv_omega

theorem affine_tables (base : BitVec 64) :
    PointAffine.ARM64.modulusTable (affineBase base) = regionSlice (constants base) 0 104 ∧
    PointAffine.ARM64.exponentTable (affineBase base) = regionSlice (constants base) 336 32 := by
  simp only [PointAffine.ARM64.modulusTable, PointAffine.ARM64.exponentTable, affineBase,
    ECDHImage.ARM64.affineTarget, constants, regionSlice, BitVec.add_assoc]
  exact ⟨rfl, rfl⟩

theorem affine_input {base : BitVec 64} {s t : State} {k : Nat} {p : PointMul.Point}
    [Prefix s] (c : Entry base s) (yes : valid (inputValue s) = true) (result : PointMul.ARM64.Result (mulEntered s) t k p) :
    PointAdd.ARM64.readPoint (affineEntered t) (PointAffine.ARM64.inputBuffer (affineEntered t)).base =
      PointAdd.ARM64.residues (PointMul.reference k p) := by
  obtain ⟨_, inputArea, _⟩ := affine_regions c yes result
  obtain ⟨_, _, _, prevArea⟩ := child_regions c yes
  have data := result.result
  rw [prevArea] at data
  rw [inputArea]
  unfold PointAdd.ARM64.readPoint
  rw [show (affineEntered t).mem = t.mem from (Child.affine.prepared (mul_return_pc c yes result)).memory]
  exact data

theorem affine_canonical {base : BitVec 64} {s t : State} {k : Nat} {p : PointMul.Point}
    [Prefix s] (c : Entry base s) (yes : valid (inputValue s) = true) (result : PointMul.ARM64.Result (mulEntered s) t k p) :
    ∀ i : Fin 3, (readLimbs (affineEntered t).mem
      ((PointAffine.ARM64.inputBuffer (affineEntered t)).base + BitVec.ofNat 64 (32 * i.val))).value < PointAffine.prime := by
  intro i
  let area := (PointAffine.ARM64.inputBuffer (affineEntered t)).base
  let q := PointMul.reference k p
  have h := affine_input c yes result
  have x : (readLimbs (affineEntered t).mem area).value = q.x.raw.val := congrArg PointAdd.Point.x h
  have y : (readLimbs (affineEntered t).mem (area + 32#64)).value = q.y.raw.val := congrArg PointAdd.Point.y h
  have z : (readLimbs (affineEntered t).mem (area + 64#64)).value = q.z.raw.val := congrArg PointAdd.Point.z h
  have limited := i.isLt
  have inds : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases inds with i0 | i1 | i2
  · rw [i0]
    change (readLimbs (affineEntered t).mem (area + 0#64)).value < _
    rw [BitVec.add_zero, x]
    exact q.x.lt
  · rw [i1]
    change (readLimbs (affineEntered t).mem (area + 32#64)).value < _
    rw [y]
    exact q.y.lt
  · rw [i2]
    change (readLimbs (affineEntered t).mem (area + 64#64)).value < _
    rw [z]
    exact q.z.lt

theorem affine_call_replay {base : BitVec 64} {s t : State} {events : List InstructionObservation} {k : Nat} {p : PointMul.Point}
    [Prefix s] (c : Entry base s) (yes : valid (inputValue s) = true) (prior : LinkedExecution (imagesAt base) s events t)
    (result : PointMul.ARM64.Result (mulEntered s) t k p) :
    LinkedExecution (imagesAt base) t (Child.affine.events t) (affineEntered t) :=
  Child.affine.linked (mul_return_pc c yes result) (prior.keeps_code (c.loaded .main)) result.live

end Crypto.Secp256k1.ECDH.ARM64
