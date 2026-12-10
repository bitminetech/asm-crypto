import Proofs.BlsG1Mul.ARMCode
import Proofs.P256PointMul.Scalar
import Proofs.ARM64.ImportedOuterControl
import Proofs.P256ModPow.ARMCode

namespace Crypto.BlsG1Mul.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs wordAt)
open Crypto.Keccak256.ARM64 (decodeChunk)

private theorem scalar_bit (w : Words) (bit : Fin 256) :
    (wordAt w (bit.val / 64)).getLsbD (bit.val % 64) = w.value.testBit bit.val := by
  have same (i : Nat) : wordAt w i = Crypto.P256.ModPow.limbAt w i := by
    match i with
    | 0 | 1 | 2 | _ + 3 => rfl
  rw [same]
  exact Crypto.P256.PointMul.scalar_limb_bit w bit

def examineBit : List Arm64.Instr :=
  [.bitfield .W64 .UBFM .x9 .x21 6 63,
   .ldr .W64 .X64 false .x10 (.RegOffset .x22 .x9 .UXTX 3),
   .dataProc2 .W64 .LSRV .x10 .x10 .x21]

def scalarAddr (s : Arm64.State) (bit : Fin 256) : BitVec 64 :=
  s.readReg64 .x22 + BitVec.ofNat 64 (8 * (bit.val / 64))

private theorem limb_at (m : Arm64.Memory) (p : BitVec 64) (bit : Fin 256) :
    m.read64 (p + BitVec.ofNat 64 (8 * (bit.val / 64))) = wordAt (readLimbs m p) (bit.val / 64) := by
  have index : bit.val / 64 ≤ 3 := by have := bit.isLt; omega
  interval_cases h : bit.val / 64 <;> simp [h, readLimbs, wordAt]

private theorem index_times_eight (bit : Fin 256) :
    ((BitVec.ofNat 64 bit.val >>> 6) <<< 3) = BitVec.ofNat 64 (8 * (bit.val / 64)) := by
  apply BitVec.eq_of_toNat_eq
  have bounded : bit.val < 2 ^ 64 := by have := bit.isLt; omega
  have reduce : bit.val % 18446744073709551616 = bit.val := Nat.mod_eq_of_lt bounded
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.mul_comm, reduce]

structure Inspected (s t : Arm64.State) (bit : Fin 256) : Prop where
  value : (t.readReg64 .x10).getLsbD 0 = (readLimbs s.mem (s.readReg64 .x22)).value.testBit bit.val
  pc : t.pc = s.pc + 12#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  status : t.status = s.status
  scalar : t.readReg64 .x22 = s.readReg64 .x22
  counter : t.readReg64 .x21 = s.readReg64 .x21
  destination : t.readReg64 .x19 = s.readReg64 .x19
  point : t.readReg64 .x20 = s.readReg64 .x20

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem inspect_effect (s : Arm64.State) (bit : Fin 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 bit.val)
    (read : s.mem.canRead (scalarAddr s bit) 8 = true) :
    Inspected s (runDecoded examineBit s) bit := by
  have bitBound : bit.val < 2 ^ 64 := by have := bit.isLt; omega
  have first : execute (.bitfield .W64 .UBFM .x9 .x21 6 63) s =
      (s.writeReg64 .x9 (BitVec.ofNat 64 bit.val >>> 6)).advancePC := by
    change (s.writeReg64 .x9 (s.readReg64 .x21 >>> 6)).advancePC = _
    rw [counter]
  let i := (s.writeReg64 .x9 (BitVec.ofNat 64 bit.val >>> 6)).advancePC
  have addr : (Arm64.evalAddrMode i (.RegOffset .x22 .x9 .UXTX 3)).1 = scalarAddr s bit := by
    change i.readReg64 .x22 + (i.readReg64 .x9 <<< 3) = _
    simp (config := {decide := true}) [i, scalarAddr, Arm64.Reg.x22, Arm64.Reg.x9,
      index_times_eight]
  have load : execute (.ldr .W64 .X64 false .x10 (.RegOffset .x22 .x9 .UXTX 3)) i =
      (i.writeReg64 .x10 (s.mem.read64 (scalarAddr s bit))).advancePC := by
    change (if !s.mem.canRead (Arm64.evalAddrMode i (.RegOffset .x22 .x9 .UXTX 3)).1 8 then
      i.setStatus (.Exception "permission fault") else
      (i.writeReg64 .x10 (s.mem.read64 (Arm64.evalAddrMode i (.RegOffset .x22 .x9 .UXTX 3)).1)).advancePC) = _
    rw [addr, read]
    rfl
  let j := (i.writeReg64 .x10 (s.mem.read64 (scalarAddr s bit))).advancePC
  have shift : execute (.dataProc2 .W64 .LSRV .x10 .x10 .x21) j =
      (j.writeReg64 .x10 (s.mem.read64 (scalarAddr s bit) >>> (bit.val % 64))).advancePC := by
    change (j.writeReg64 .x10 (j.readReg64 .x10 >>> ((j.readReg64 .x21).toNat % 64))).advancePC = _
    simp (config := {decide := true}) [j, i, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x21, counter,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt bitBound]
  change Inspected s (execute (.dataProc2 .W64 .LSRV .x10 .x10 .x21)
    (execute (.ldr .W64 .X64 false .x10 (.RegOffset .x22 .x9 .UXTX 3))
      (execute (.bitfield .W64 .UBFM .x9 .x21 6 63) s))) bit
  rw [first, load, shift]
  constructor
  · have result : ((j.writeReg64 .x10 (s.mem.read64 (scalarAddr s bit) >>> (bit.val % 64))).advancePC).readReg64
        .x10 = s.mem.read64 (scalarAddr s bit) >>> (bit.val % 64) := by
      simp (config := {decide := true}) [Arm64.Reg.x10]
    rw [result]
    simpa only [BitVec.getLsbD_ushiftRight, Nat.zero_add, scalarAddr, limb_at] using
      scalar_bit (readLimbs s.mem (s.readReg64 .x22)) bit
  all_goals simp (config := {decide := true}) [j, i, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x19,
    Arm64.Reg.x22, Arm64.Reg.x21, Arm64.Reg.x20, BitVec.add_assoc]

theorem inspect_code :
    ((Crypto.BlsG1MulImage.arm64Instructions.drop 59).take 3).mapM decodeChunk = some examineBit := by
  decide +kernel

#print axioms inspect_effect
#print axioms inspect_code
end Crypto.BlsG1Mul.ARM64
