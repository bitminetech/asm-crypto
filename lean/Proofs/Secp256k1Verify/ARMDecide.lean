import Proofs.Secp256k1Verify.ARMMatchCode

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open ECDH.ARM64 (Reads)
open Sign (bit64)
open Crypto.P256.PointLoad.ARM64 (limbs)

structure Decided (s t : State) (b : Bool) : Prop where
  flag : t.readReg64 .x23 = bit64 b
  pc : t.pc = s.pc + 48#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  output : t.readReg64 .x22 = s.readReg64 .x22
  live : t.status = s.status
  platform : t.readReg64 .x18 = s.readReg64 .x18

private theorem test_zero (x : BitVec 64) :
    (AddWithCarry64 x 0xffffffffffffffff#64 true).2.z = (x == 0#64) := by
  simp [AddWithCarry64]
  bv_kernel

set_option maxHeartbeats 9000000 in
theorem compare_effect (s : State) (read : Reads s.mem (s.sp + 544#64)) :
    Decided s (runDecoded compareR s)
      ((limbs s).value == (readLimbs s.mem (s.sp + 544#64)).value) := by
  rw [← difference_zero]
  have h₀ := read 0
  have h₁ := read 1
  have h₂ := read 2
  have h₃ := read 3
  simp [BitVec.add_assoc] at h₀ h₁ h₂ h₃
  constructor <;> simp (config := {decide := true}) [compareR,addImm,runDecoded,execInstWithSvc,
    execAddSubImm,evalAddSub,execLdp,checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,
    evalAddrMode,Memory.readSized,State.writeReg,State.readReg,State.writeReg64,State.readReg64,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,addWithCarry64_add,h₀,h₁,h₂,h₃,
    execCondSelect,ConditionHolds,execLogicalShift,evalLogical,shiftVal,shift64,State.setPState,
    test_zero,limbs,readLimbs,difference,bit64]

  split_ifs <;> first | rfl | tauto

end Crypto.Secp256k1.Verify.ARM64
