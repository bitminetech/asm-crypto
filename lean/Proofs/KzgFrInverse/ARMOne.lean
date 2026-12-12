import Proofs.KzgFrInverse.ARMFixedCopy
import Proofs.KzgFrInverse.ARMPowerSetup
import Proofs.KzgFrInverse.ARMProductMemory
import Proofs.KzgFrInverse.Literals

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite writeWords_outside read64_eq_of_cells)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)

def oneAddress (base : Word) : Word := base + BitVec.ofNat 64 arm64OneOffset

def pointAtOne : List Instr := setOne.take 3

def assignOne (s : State) : State :=
  let selected := (s.writeReg64 .x11 (s.pc + BitVec.ofNat 64 (arm64OneOffset - 0x40))).writeReg64 .x12 s.sp
  selected.setPC (s.pc + 12#64)

theorem one_pointer_effect (s : State) : runDecoded pointAtOne s = assignOne s := by
  have offset : BitVec.ofNat 64 (arm64OneOffset - 40 - 0x40) + 40#64 =
      BitVec.ofNat 64 (arm64OneOffset - 0x40) := by decide +kernel
  simp (config := {decide := true}) [pointAtOne, setOne, assignOne, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.advancePC, State.setPC, State.readReg64,
    State.writeReg64, State.readReg, State.writeReg, RegFile.read, RegFile.write, Reg.x11, Reg.x12,
    BitVec.add_assoc, offset]
  funext i
  by_cases same : i = 11#5 <;> simp [same]

theorem one_pointer (s : State) (base : Word) (pc : s.pc = base + 0x40#64) :
    (assignOne s).readReg64 .x11 = oneAddress base ∧ (assignOne s).readReg64 .x12 = s.sp ∧
      (assignOne s).pc = s.pc + 12#64 ∧ (assignOne s).sp = s.sp ∧
      (assignOne s).mem = s.mem ∧ (assignOne s).status = s.status := by
  have offset : 0x40#64 + BitVec.ofNat 64 (arm64OneOffset - 0x40) = BitVec.ofNat 64 arm64OneOffset := by
    decide +kernel
  simp (config := {decide := true}) [assignOne, oneAddress, State.setPC, State.readReg64,
    State.writeReg64, RegFile.read, RegFile.write, Reg.x11, Reg.x12, pc, BitVec.add_assoc, offset]

theorem one_program : setOne = pointAtOne ++ copyAt 0 ++ copyAt 16 := rfl

end Crypto.Kzg.FrInverse.ARM64
