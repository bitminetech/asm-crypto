import Proofs.Secp256k1ModPow.ARMIteration
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs ReadBlock WriteBlock)
open Crypto.X25519.Mul.ARM64 (mov movz)
open Crypto.Poly1305.ARM64 (run_append)

def allocate : List Arm64.Instr :=
  [.addSubImm .W64 .SUB .sp .sp 96 false, mov .x19 .x3, mov .x20 .x1, mov .x21 .x2]

def counterInit : List Arm64.Instr := [movz .x22 255]

theorem enter_shape : enter = saveCode 96 ++ allocate ++ copyWords .sp .x0 0 0 ++ copyWords .sp .x21 32 40 ++ counterInit := by
  rfl

structure Allocated (s out : Arm64.State) : Prop where
  stack : out.sp = s.sp - 96#64
  memory : out.mem = s.mem
  status : out.status = s.status
  pc : out.pc = s.pc + 16#64
  result : out.readReg64 .x19 = s.readReg64 .x3
  base : out.readReg64 .x0 = s.readReg64 .x0
  exponent : out.readReg64 .x20 = s.readReg64 .x1
  table : out.readReg64 .x21 = s.readReg64 .x2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem allocate_effect (s : Arm64.State) : Allocated s (runDecoded allocate s) := by
  have minus : (Arm64.AddWithCarry64 s.sp (18446744073709551519#64) true).1 = s.sp - 96#64 :=
    addWithCarry64_sub s.sp 96#64
  constructor <;> simp (config := {decide := true}) [allocate, mov, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.Reg.x3, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.write, Arm64.RegFile.read, addWithCarry64_add, minus, BitVec.add_assoc]

def opened (s : Arm64.State) : Arm64.State := runDecoded (saveCode 96 ++ allocate) s

structure Opened (s out : Arm64.State) : Prop where
  stack : out.sp = s.sp - 192#64
  memory : out.mem = frameMem s 96
  status : out.status = s.status
  pc : out.pc = s.pc + 44#64
  result : out.readReg64 .x19 = s.readReg64 .x3
  base : out.readReg64 .x0 = s.readReg64 .x0
  exponent : out.readReg64 .x20 = s.readReg64 .x1
  table : out.readReg64 .x21 = s.readReg64 .x2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem opened_effect (s : Arm64.State) (aligned : s.spAligned = true) (frame : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Opened s (opened s) := by
  unfold opened
  rw [run_append, enter_code s 96 aligned frame writable]
  let frameState := enteredState s 96
  have next : Allocated frameState (runDecoded allocate frameState) := allocate_effect frameState
  change Opened s (runDecoded allocate frameState)
  refine ⟨?_, next.memory, next.status, ?_, ?_, ?_, ?_, ?_⟩
  · rw [next.stack]
    change (s.sp - 96#64) - 96#64 = s.sp - 192#64
    rw [BitVec.sub_sub]
    rfl
  · rw [next.pc]
    change s.pc + 28#64 + 16#64 = s.pc + 44#64
    rw [BitVec.add_assoc]
    rfl
  · rw [next.result]; rfl
  · rw [next.base]; rfl
  · rw [next.exponent]; rfl
  · rw [next.table]; rfl

theorem counter_effect (s : Arm64.State) :
    runDecoded counterInit s = (s.writeReg64 .x22 255#64).advancePC := rfl

end Crypto.Secp256k1.ModPow.ARM64
