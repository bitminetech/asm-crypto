import Proofs.KzgChallenge.ARMArguments

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.Challenge.ARM64.Qualified

open Arm64 (Instr State Reg)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Kzg.Challenge.Profiles
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)

inductive CallSite where
  | sha | digest
  deriving DecidableEq

def CallSite.offset : CallSite → Nat
  | .sha => 176
  | .digest => 192

def CallSite.target : CallSite → Linked → Int
  | .sha, image => image.shaDelta
  | .digest, image => image.digestDelta

def CallSite.edge (site : CallSite) (image : Linked) : Instr :=
  .bl (BitVec.ofInt 64 (site.target image - site.offset))

def CallSite.arguments : CallSite → List Instr
  | .sha =>
    [movePointer .x0 .x22, .addSubImm .W64 .ADD .x1 .x22 32 true,
     .addSubImm .W64 .ADD .x1 .x1 128 false]
  | .digest =>
    [movePointer .x1 .x19, .addSubImm .W64 .ADD .x0 .x22 32 true,
     .addSubImm .W64 .ADD .x0 .x0 128 false]

def CallSite.registers : CallSite → State → State
  | .sha, s =>
    (((s.writeReg64 .x0 (s.readReg64 .x22)).writeReg64 .x1 (s.readReg64 .x22 + 131200#64)).setPC (s.pc + 12#64))
  | .digest, s =>
    (((s.writeReg64 .x1 (s.readReg64 .x19)).writeReg64 .x0 (s.readReg64 .x22 + 131200#64)).setPC (s.pc + 12#64))

theorem helper_arguments (site : CallSite) (s : State) :
    runDecoded site.arguments s = site.registers s := by
  cases site <;>
    simp (config := {decide := true}) [CallSite.arguments, CallSite.registers, movePointer, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x19,
      Arm64.Reg.x22, BitVec.add_assoc, addWithCarry64_add]
  all_goals
    funext i
    by_cases zero : i = 0#5 <;> by_cases one : i = 1#5 <;> simp_all (config := {decide := true})

theorem probe_call (profile : Profile) (site : CallSite) :
    checkStraightLine (routineImage (chunks profile.probe)) (site.offset - 12) site.arguments = true ∧
      ((program profile.probe 0#64).readWordOff site.offset).bind Arm64.decode = some (site.edge profile.probe) := by
  cases profile <;> cases site <;> decide +kernel

theorem delivery_call (profile : Profile) (site : CallSite) :
    checkStraightLine (routineImage (chunks profile.delivery)) (site.offset - 12) site.arguments = true ∧
      ((program profile.delivery 0#64).readWordOff site.offset).bind Arm64.decode =
        some (site.edge profile.delivery) := by
  cases profile <;> cases site <;> decide +kernel

theorem edge_effect (image : Linked) (site : CallSite) (s : State) (base : BitVec 64)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    runDecoded [site.edge image] s =
      (s.writeReg64 .lr (base + BitVec.ofNat 64 (site.offset + 4))).setPC
        (base + BitVec.ofInt 64 (site.target image)) := by
  have link : s.pc + 4#64 = base + BitVec.ofNat 64 (site.offset + 4) := by
    rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
  have jump : s.pc + BitVec.ofInt 64 (site.target image - site.offset) =
      base + BitVec.ofInt 64 (site.target image) := by
    rw [pc, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 2
    omega
  change (s.writeReg64 .lr (s.pc + 4#64)).setPC
    (s.pc + BitVec.ofInt 64 (site.target image - site.offset)) = _
  rw [link, jump]

#print axioms edge_effect

end Crypto.Kzg.Challenge.ARM64.Qualified
