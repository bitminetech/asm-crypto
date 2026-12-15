import Proofs.Secp256k1PointMul.Code
import Proofs.Secp256k1PointMul.Scalar
import Proofs.ARM64.ImportedOuterControl
import Proofs.P256ModPow.ARMCode

namespace Crypto.Secp256k1.PointMul.ARM64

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
  exact scalar_limb_bit w bit

def examineBit : List Arm64.Instr :=
  [.bitfield .W64 .UBFM .x9 .x21 6 63,
   .ldr .W64 .X64 false .x10 (.RegOffset .x20 .x9 .UXTX 3),
   .dataProc2 .W64 .LSRV .x10 .x10 .x21]

def scalarAddr (s : Arm64.State) (bit : Fin 256) : BitVec 64 :=
  s.readReg64 .x20 + BitVec.ofNat 64 (8 * (bit.val / 64))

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
  value : (t.readReg64 .x10).getLsbD 0 = (readLimbs s.mem (s.readReg64 .x20)).value.testBit bit.val
  pc : t.pc = s.pc + 12#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  status : t.status = s.status
  scalar : t.readReg64 .x20 = s.readReg64 .x20
  counter : t.readReg64 .x21 = s.readReg64 .x21
  destination : t.readReg64 .x19 = s.readReg64 .x19
  pool : t.readReg64 .x28 = s.readReg64 .x28
  zero : t.readReg64 .x0 = s.readReg64 .x0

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
  have addr : (Arm64.evalAddrMode i (.RegOffset .x20 .x9 .UXTX 3)).1 = scalarAddr s bit := by
    change i.readReg64 .x20 + (i.readReg64 .x9 <<< 3) = _
    simp (config := {decide := true}) [i, scalarAddr, Arm64.Reg.x20, Arm64.Reg.x9,
      index_times_eight]
  have load : execute (.ldr .W64 .X64 false .x10 (.RegOffset .x20 .x9 .UXTX 3)) i =
      (i.writeReg64 .x10 (s.mem.read64 (scalarAddr s bit))).advancePC := by
    change (if !s.mem.canRead (Arm64.evalAddrMode i (.RegOffset .x20 .x9 .UXTX 3)).1 8 then
      i.setStatus (.Exception "permission fault") else
      (i.writeReg64 .x10 (s.mem.read64 (Arm64.evalAddrMode i (.RegOffset .x20 .x9 .UXTX 3)).1)).advancePC) = _
    rw [addr, read]
    rfl
  let j := (i.writeReg64 .x10 (s.mem.read64 (scalarAddr s bit))).advancePC
  have shift : execute (.dataProc2 .W64 .LSRV .x10 .x10 .x21) j =
      (j.writeReg64 .x10 (s.mem.read64 (scalarAddr s bit) >>> (bit.val % 64))).advancePC := by
    change (j.writeReg64 .x10 (j.readReg64 .x10 >>> ((j.readReg64 .x21).toNat % 64))).advancePC = _
    simp (config := {decide := true}) [j, i, Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x21, counter,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt bitBound]
  change Inspected s (execute (.dataProc2 .W64 .LSRV .x10 .x10 .x21)
    (execute (.ldr .W64 .X64 false .x10 (.RegOffset .x20 .x9 .UXTX 3))
      (execute (.bitfield .W64 .UBFM .x9 .x21 6 63) s))) bit
  rw [first, load, shift]
  constructor
  · have result : ((j.writeReg64 .x10 (s.mem.read64 (scalarAddr s bit) >>> (bit.val % 64))).advancePC).readReg64
        .x10 = s.mem.read64 (scalarAddr s bit) >>> (bit.val % 64) := by
      simp (config := {decide := true}) [Arm64.Reg.x10]
    rw [result]
    simpa only [BitVec.getLsbD_ushiftRight, Nat.zero_add, scalarAddr, limb_at] using
      scalar_bit (readLimbs s.mem (s.readReg64 .x20)) bit
  all_goals simp (config := {decide := true}) [j, i, Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x19,
    Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x28, BitVec.add_assoc]

def mulLatch : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .x21 .x21 1 false, .bCond .GE (-96#64)]

def afterMulLatch (s : Arm64.State) := runDecoded mulLatch s

structure MulLatchView (s out : Arm64.State) (i : Fin 256) : Prop where
  pc : out.pc = (if 0 < i.val then s.pc - 92#64 else s.pc + 8#64)
  counter : out.readReg64 .x21 = s.readReg64 .x21 - 1#64
  scalar : out.readReg64 .x20 = s.readReg64 .x20
  result : out.readReg64 .x19 = s.readReg64 .x19
  pool : out.readReg64 .x28 = s.readReg64 .x28
  sp : out.sp = s.sp
  mem : out.mem = s.mem
  status : out.status = s.status

private theorem stillCounting : ∀ i : Fin 256,
    Arm64.ConditionHolds .GE (Arm64.AddWithCarry64 (BitVec.ofNat 64 i.val) (~~~1#64) true).2 =
      decide (0 < i.val) := by decide +kernel

set_option maxRecDepth 8192 in
theorem mulLatch_effect (s : Arm64.State) (i : Fin 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    MulLatchView s (afterMulLatch s) i := by
  let step := execute (.addSubImm .W64 .SUBS .x21 .x21 1#12 false) s
  have update : step = ((s.writeReg64 .x21 (s.readReg64 .x21 - 1#64)).setPState
      (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2).advancePC := by
    unfold step execute
    change ((s.writeReg64 .x21 (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).1).setPState
      (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2).advancePC = _
    rw [addWithCarry64_sub]
  have condition : Arm64.ConditionHolds .GE step.pstate = decide (0 < i.val) := by
    rw [update]
    change Arm64.ConditionHolds .GE (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2 = _
    rw [counter]
    exact stillCounting i
  have sequence : afterMulLatch s = execute (.bCond .GE (-96#64)) step := rfl
  rw [sequence]
  change MulLatchView s
    (if Arm64.ConditionHolds .GE step.pstate then step.setPC (step.pc + (-96#64)) else step.advancePC) i
  rw [condition]
  by_cases more : 0 < i.val <;>
    constructor <;> simp (config := {decide := true}) [more, update, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.setPState, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem control_slices :
    ((PointMulImage.ARM64.instructions.drop 47).take 3).mapM decodeChunk = some examineBit ∧
    ((PointMulImage.ARM64.instructions.drop 63).take 2).mapM decodeChunk = some mulLatch := by
  decide +kernel

end Crypto.Secp256k1.PointMul.ARM64
