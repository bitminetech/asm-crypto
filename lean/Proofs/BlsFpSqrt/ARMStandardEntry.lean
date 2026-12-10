import Models.BlsFpSqrtStandardImage
import Proofs.Poly1305.ARM64Code
import Proofs.BlsFpCanonical.ARMEntry

namespace Crypto.BlsFpSqrt.ARM64.Standard

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFpSqrt.Standard
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem saveCode)

abbrev Address := BitVec 64

def wrapperCode : List Arm64.Instr := (Crypto.BlsFpSqrt.Standard.arm64Instructions.mapM decodeChunk).getD []
def slice (start stop : Nat) : List Arm64.Instr :=
  (wrapperCode.drop (start / 4)).take ((stop - start) / 4)
def enter : List Arm64.Instr := slice 0 0x34

theorem decoded : (Crypto.BlsFpSqrt.Standard.arm64Instructions.mapM decodeChunk).isSome = true := by decide +kernel

def candidateAt (s : State) : Address := s.sp - 192#64
def squareAt (s : State) : Address := candidateAt s + 48#64

def exponentAt (base : Address) : Address := base + BitVec.ofNat 64 Crypto.BlsFpSqrt.Standard.arm64ExponentDelta
def powAt (base : Address) : Address := base + BitVec.ofInt 64 Crypto.BlsFpSqrt.Standard.arm64PowDelta
def mulAt (base : Address) : Address := base + BitVec.ofInt 64 Crypto.BlsFpSqrt.Standard.arm64MulDelta

def setup : List Instr :=
  [.addSubImm .W64 .SUB .sp .sp 96 false,
   .logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0,
   .logicalShift .W64 .ORR .x20 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x0 .xzr .x0 .LSL 0,
   .adr false .x1 (BitVec.ofNat 64 (Crypto.BlsFpSqrt.Standard.arm64ExponentDelta - 44)),
   .addSubImm .W64 .ADD .x2 .sp 0 false]

theorem entry_shape : enter = saveCode 96#64 ++ setup := by
  decide +kernel

def prepared (s : State) : State :=
  let framed := enteredState s 96#64
  framed
    |>.writeReg64 .sp (candidateAt s)
    |>.writeReg64 .x19 (s.readReg64 .x1)
    |>.writeReg64 .x20 (s.readReg64 .x0)
    |>.writeReg64 .x0 (s.readReg64 .x0)
    |>.writeReg64 .x1 (exponentAt s.pc)
    |>.writeReg64 .x2 (candidateAt s)
    |>.setPC (s.pc + 52#64)

structure EntryGrants (s : State) : Prop where
  aligned : s.spAligned = true
  savedAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  saved : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

private theorem allocate (s : State) :
    runDecoded [.addSubImm .W64 .SUB .sp .sp 96 false] s =
      (s.writeReg64 .sp (s.sp - 96#64)).setPC (s.pc + 4#64) := by
  have value : (AddWithCarry64 s.sp 18446744073709551519#64 true).1 = s.sp - 96#64 :=
    addWithCarry64_sub s.sp 96#64
  simp [runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, value]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem entry_effect (s : State) (grants : EntryGrants s) :
    runDecoded enter s = prepared s := by
  rw [entry_shape, run_append, enter_code _ _ grants.aligned grants.savedAligned grants.saved]
  have address : (enteredState s 96#64).sp - 96#64 = candidateAt s := by
    change s.sp - 96#64 - 96#64 = s.sp - 192#64
    rw [BitVec.sub_sub]
    rfl
  change runDecoded (setup.tail) (runDecoded [setup.head!] (enteredState s 96#64)) = _
  rw [show setup.head! = .addSubImm .W64 .SUB .sp .sp 96 false from rfl, allocate, address]
  simp (config := {decide := true}) [prepared, setup, runDecoded, execInstWithSvc,
    execLogicalShift, execAddSubImm, evalAddSub, evalLogical, shiftVal, shift64,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setPC,
    State.advancePC, RegFile.read, RegFile.write, addWithCarry64_add, BitVec.add_assoc,
    enteredState, exponentAt, Crypto.BlsFpSqrt.Standard.arm64ExponentDelta, State.setMem]
  all_goals try bv_omega

def squareSetup : List Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0 false,
   .addSubImm .W64 .ADD .x1 .sp 0 false,
   .addSubImm .W64 .ADD .x2 .sp 48 false]

theorem square_shape : slice 0x38 0x44 = squareSetup := by decide +kernel

structure SquarePrepared (s out : State) : Prop where
  pc : out.pc = s.pc + 12#64
  stack : out.sp = s.sp
  first : out.readReg64 .x0 = s.sp
  second : out.readReg64 .x1 = s.sp
  result : out.readReg64 .x2 = s.sp + 48#64
  memory : out.mem = s.mem
  status : out.status = s.status

theorem square_prepare (s : State) : SquarePrepared s (runDecoded squareSetup s) := by
  constructor <;>
    simp (config := {decide := true}) [squareSetup, runDecoded, execInstWithSvc,
      execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, State.setPC, State.advancePC, RegFile.read,
      RegFile.write, BitVec.add_assoc]

theorem pow_call_shape : slice 0x34 0x38 =
    [.bl (BitVec.ofInt 64 (Crypto.BlsFpSqrt.Standard.arm64PowDelta - 52))] := by
  decide +kernel

theorem mul_call_shape : slice 0x44 0x48 =
    [.bl (BitVec.ofInt 64 (Crypto.BlsFpSqrt.Standard.arm64MulDelta - 68))] := by
  decide +kernel

end Crypto.BlsFpSqrt.ARM64.Standard
