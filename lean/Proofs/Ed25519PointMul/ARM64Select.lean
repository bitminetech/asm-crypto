import Proofs.Ed25519PointMul.ARM64Mask
import Proofs.Ed25519PointMul.Reference
import Proofs.Ed25519PointAdd.ARM64Entry
import Proofs.Ed25519PublicKey.ARM64PointSelectLoop
import Proofs.Ed25519PublicKey.ARM64PointMulLatch

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.Ed25519.PointEncode (PointBytes WellFormed fields coordinate)
open Crypto.Ed25519.PublicKey.ARM64
  (SelectInput selectPrefix selectPrefix_effect selectPrefix_word selectedFieldWord scalarSelected scalarAddress
    afterMulLatch mulLatch_effect)

def scalarAt (s : State) (ptr : BitVec 64) : ScalarBytes :=
  Vector.ofFn fun j => UInt8.ofBitVec (s.mem.read8 (ptr + BitVec.ofNat 64 j.val))

private theorem parts : ∀ i : Fin 256,
    (BitVec.ofNat 64 i.val >>> 3) = BitVec.ofNat 64 (i.val / 8) ∧
    ((BitVec.ofNat 64 i.val &&& 7#64).toNat % 64) = i.val % 8 := by decide +kernel

theorem selectedBit (s : State) (i : Fin 256) (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    scalarSelected s = ScalarBit (scalarAt s (s.readReg64 .x20)) i.val := by
  rw [scalarBit_byte]
  unfold scalarSelected scalarAddress
  rw [index, (parts i).1, (parts i).2, BitVec.getLsbD_ushiftRight, Nat.add_zero,
    BitVec.getLsbD_setWidth]
  simp only [show i.val % 8 < 64 by have := Nat.mod_lt i.val (by decide : 0 < 8); omega,
    decide_true, Bool.true_and, scalarAt, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]

theorem selectBytes (s : State) (b : Bool) (ready : SelectInput s b) :
    pointAt (selectPrefix s 16) s.sp = pointAt s (s.sp + if b then 128#64 else 0#64) := by
  apply Vector.ext
  intro k hk
  let i : Fin 16 := ⟨k / 8, by omega⟩
  let j : Fin 8 := ⟨k % 8, Nat.mod_lt _ (by decide)⟩
  have eq := selectPrefix_word s b ready i
  unfold selectedFieldWord Crypto.SHA512Block.RISCV64.wordOffset at eq
  simp only [pointAt, Vector.getElem_ofFn]
  apply congrArg UInt8.ofBitVec
  have byte := congrArg (fun word : BitVec 64 => BitVec.extractLsb' (8 * j.val) 8 word) eq
  dsimp only at byte
  rw [Crypto.HMACSHA256.ARM64.read64_byte, Crypto.HMACSHA256.ARM64.read64_byte] at byte
  have address : BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val = BitVec.ofNat 64 k := by
    rw [← BitVec.ofNat_add]
    congr 1
    dsimp [i, j]
    omega
  let offset : BitVec 64 := if b then 128 else 0
  have pointer : s.sp + BitVec.ofNat 64 (8 * i.val) + offset + BitVec.ofNat 64 j.val =
      s.sp + offset + BitVec.ofNat 64 k := by
    rw [BitVec.add_assoc s.sp _ offset, BitVec.add_comm (BitVec.ofNat 64 (8 * i.val)) offset,
      ← BitVec.add_assoc s.sp offset _, BitVec.add_assoc (s.sp + offset), address]
  change (selectPrefix s 16).mem.read8 _ = s.mem.read8 (s.sp + _ + offset + _) at byte
  rw [pointer, BitVec.add_assoc, address] at byte
  exact byte

theorem localRound {s : State} (i : Fin 256) (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (readable : s.mem.canRead (scalarAddress s) 1 = true)
    (ready : SelectInput (maskReady s) (!scalarSelected s)) :
    let out := afterMulLatch (selectPrefix (maskReady s) 16)
    out.sp = s.sp ∧ out.readReg64 .x21 = BitVec.ofNat 64 i.val - 1#64 ∧
      pointAt out out.sp =
        if ScalarBit (scalarAt s (s.readReg64 .x20)) i.val then pointAt s s.sp else pointAt s (s.sp + 128) := by
  let masked := maskReady s
  let selected := selectPrefix masked 16
  have m := mulMask_effect s readable
  have chose := selectPrefix_effect masked _ ready 16 (by decide)
  have out := mulLatch_effect selected i (chose.index.trans (m.index.trans index))
  refine ⟨out.sp.trans (chose.stack.trans m.stack), out.counter.trans (congrArg (· - 1#64) (chose.index.trans (m.index.trans index))), ?_⟩
  have v := selectBytes masked _ ready
  change pointAt (afterMulLatch selected) _ = _
  rw [out.sp, chose.stack, show pointAt (afterMulLatch selected) masked.sp =
      pointAt selected masked.sp by unfold pointAt; rw [out.mem], v]
  rw [← selectedBit s i index]
  change pointAt masked (masked.sp + _) = _
  rw [m.stack, show ∀ p, pointAt masked p = pointAt s p by intro p; unfold pointAt; rw [m.mem]]
  cases scalarSelected s <;> simp

end Crypto.Ed25519.PointMul.ARM64
