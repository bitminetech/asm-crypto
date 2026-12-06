import Proofs.Ed25519PublicKey.ARM64PointDoubling
import Proofs.Ed25519PublicKey.ARM64PointSelectLoop

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Poly1305.ARM64 (leave_caller releaseLocals)
open Crypto.HMACSHA256.ARM64 (restoreState restoreRegs)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.SHA512Block.RISCV64 (wordOffset)

structure PointReturnRead (op : PointOperation) (s : Arm64.State) : Prop where
  aligned : (((pointWorked op s).sp + (coreLocals op).zeroExtend 64) &&& 15#64 == 0#64) = true
  readable : ∀ i : Fin 12, (pointWorked op s).mem.canRead
    ((pointWorked op s).sp + (coreLocals op).zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem pointReturned_mem {op s} (ready : PointReturnRead op s) :
    (pointReturned op s).mem = (pointWorked op s).mem := by
  unfold pointReturned pointRestoreCode
  rw [leave_caller _ _ ready.aligned ready.readable]
  rfl

private theorem pointAt_same {s t : Arm64.State} (p : BitVec 64) (same : s.mem = t.mem) :
    pointAt s p = pointAt t p := by
  unfold pointAt fieldAt
  rw [same]

attribute [local irreducible] pointReturned pointWorked checkedAddition checkedDoubling

set_option maxHeartbeats 3500000 in
theorem pointAdded_result {base s} (place : PointCorePlacement .addition base s)
    (slots : PointSlots .addition (pointOperands .addition s)) (constant : CoefficientReads .addition s)
    (ret : PointReturnRead .addition s) :
    (pointAt (pointReturned .addition s) ((pointOperands .addition s).readReg64 .x19)).point =
      Crypto.Ed25519.PublicKey.add
        (stackPoint (pointOperands .addition s) 0).point
        (stackPoint (pointOperands .addition s) 128).point := by
  have output := (checkedAddition place slots constant).result
  rw [pointAt_same _ (pointReturned_mem ret)]
  exact output

set_option maxHeartbeats 3500000 in
theorem pointDoubled_result {base s} (place : PointCorePlacement .doubling base s)
    (slots : PointSlots .doubling (pointOperands .doubling s)) (constant : CoefficientReads .doubling s)
    (ret : PointReturnRead .doubling s) :
    (pointAt (pointReturned .doubling s) ((pointOperands .doubling s).readReg64 .x19)).point =
      Crypto.Ed25519.PublicKey.double (stackPoint (pointOperands .doubling s) 0).point := by
  have output := (checkedDoubling place slots constant).result
  rw [pointAt_same _ (pointReturned_mem ret)]
  exact output

attribute [local irreducible] selectPrefix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem selectPrefix_field (s : Arm64.State) (b : Bool) (ready : SelectInput s b) (i : Fin 4) :
    fieldAt (selectPrefix s 16) (s.sp + BitVec.ofNat 64 (32 * i.val)) =
      fieldAt s (s.sp + (if b then 128#64 else 0#64) + BitVec.ofNat 64 (32 * i.val)) := by
  have word (j : Fin 4) :
      (selectPrefix s 16).mem.read64 (s.sp + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * j.val)) =
        s.mem.read64 (s.sp + (if b then 128#64 else 0#64) + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * j.val)) := by
    let k : Fin 16 := ⟨4 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
    have observed := selectPrefix_word s b ready k
    have off : wordOffset k.val = BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * j.val) := by
      unfold wordOffset
      rw [← BitVec.ofNat_add]
      congr 1
      dsimp only [k]
      omega
    rw [selectedFieldWord, off] at observed
    have rhs : ∀ d : BitVec 64,
        s.sp + d + (if b then 128#64 else 0#64) = s.sp + (if b then 128#64 else 0#64) + d := by
      intro d
      ac_rfl
    rw [rhs] at observed
    simpa only [BitVec.add_assoc] using observed
  have a : (selectPrefix s 16).mem.read64 (s.sp + BitVec.ofNat 64 (32 * i.val)) =
      s.mem.read64 (s.sp + (if b then 128#64 else 0#64) + BitVec.ofNat 64 (32 * i.val)) := by
    simpa using word 0
  unfold fieldAt readWords
  rw [a]
  have x : (selectPrefix s 16).mem.read64 (s.sp + BitVec.ofNat 64 (32 * i.val) + 8) =
      s.mem.read64 (s.sp + (if b then 128#64 else 0#64) + BitVec.ofNat 64 (32 * i.val) + 8) := word 1
  have y : (selectPrefix s 16).mem.read64 (s.sp + BitVec.ofNat 64 (32 * i.val) + 16) =
      s.mem.read64 (s.sp + (if b then 128#64 else 0#64) + BitVec.ofNat 64 (32 * i.val) + 16) := word 2
  have z : (selectPrefix s 16).mem.read64 (s.sp + BitVec.ofNat 64 (32 * i.val) + 24) =
      s.mem.read64 (s.sp + (if b then 128#64 else 0#64) + BitVec.ofNat 64 (32 * i.val) + 24) := word 3
  rw [x, y, z]

attribute [local irreducible] fieldAt

theorem selectPrefix_point (s : Arm64.State) (b : Bool) (ready : SelectInput s b) :
    pointAt (selectPrefix s 16) s.sp = pointAt s (s.sp + if b then 128#64 else 0#64) := by
  have x : fieldAt (selectPrefix s 16) s.sp = fieldAt s (s.sp + if b then 128#64 else 0#64) := by
    simpa using selectPrefix_field s b ready 0
  have y : fieldAt (selectPrefix s 16) (s.sp + 32) = fieldAt s (s.sp + (if b then 128#64 else 0#64) + 32) :=
    selectPrefix_field s b ready 1
  have z : fieldAt (selectPrefix s 16) (s.sp + 64) = fieldAt s (s.sp + (if b then 128#64 else 0#64) + 64) :=
    selectPrefix_field s b ready 2
  have t : fieldAt (selectPrefix s 16) (s.sp + 96) = fieldAt s (s.sp + (if b then 128#64 else 0#64) + 96) :=
    selectPrefix_field s b ready 3
  simp only [pointAt, x, y, z, t]

end Crypto.Ed25519.PublicKey.ARM64
