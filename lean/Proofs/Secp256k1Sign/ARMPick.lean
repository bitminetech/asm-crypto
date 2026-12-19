import Proofs.Secp256k1Sign.Pick
import Proofs.Secp256k1Sign.ARMReduction

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.Secp256k1.PublicKey (limbOr)
open ECDH.ARM64 (run_append)

set_option maxRecDepth 20000
set_option maxHeartbeats 3800000

def qualify (isR : Bool) : List Instr :=
  let r := if isR then Reg.x20 else Reg.x13
  [.logicalShift .W64 .ORR .x13 .x9 .x10 .LSL 0,
   .logicalShift .W64 .ORR .x14 .x11 .x12 .LSL 0,
   .logicalShift .W64 .ORR r .x13 .x14 .LSL 0,
   .addSubImm .W64 .SUBS .xzr r 0 false,
   .condSelect .W64 .CSEL .x22 .x22 .xzr .NE]

def pick : List Instr :=
  [.logicalShift .W64 .BIC .x22 .x22 .x23 .LSL 0,
   .logicalShift .W64 .ORR .x23 .x23 .x22 .LSL 0]

theorem pick_bytes (os) :
    span os 240 5 = qualify true ∧ span os 298 7 = qualify false ++ pick := by
  cases os <;> decide +kernel

private theorem test_zero (x : BitVec 64) :
    (AddWithCarry64 x 0xffffffffffffffff#64 true).2.z = (x == 0#64) := by
  simp [AddWithCarry64]
  bv_kernel

structure Qualified (s t : State) (b : Bool) : Prop where
  flag : t.readReg64 .x22 = bit64 (b && nonzero (limbs s))
  words : limbs t = limbs s
  pc : t.pc = s.pc + 20#64
  memory : t.mem = s.mem
  live : t.status = s.status
  stack : t.sp = s.sp
  saved : ∀ i : BitVec 5, 18#5 ≤ i → i < 31#5 → i ≠ 20#5 → i ≠ 22#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem qualify_effect (isR : Bool) (s : State) (b : Bool) (flag : s.readReg64 .x22 = bit64 b) :
    Qualified s (runDecoded (qualify isR) s) b := by
  change s.regs.regs 22#5 = bit64 b at flag
  cases isR <;> constructor
  all_goals try
    intro i lo hi h20 h22
    have h13 : i ≠ 13#5 := by bv_omega
    have h14 : i ≠ 14#5 := by bv_omega
    simp [qualify, runDecoded, execInstWithSvc, execCondSelect, execAddSubImm, execLogicalShift, evalLogical,
      evalAddSub, State.writeReg, State.writeReg64, State.readReg64, State.setPState, State.advancePC,
      RegFile.read, RegFile.write, Reg.x13, Reg.x14, Reg.x20, Reg.x22, h13,h14,h20,h22]
  all_goals simp (config := {decide := true})
    [qualify,runDecoded,execInstWithSvc,execCondSelect,ConditionHolds,execAddSubImm,
     evalAddSub,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,State.writeReg,
     State.readReg64,State.writeReg64,State.advancePC,State.setPState,RegFile.read,RegFile.write,
     BitVec.add_assoc,limbs,nonzero,limbOr,BitVec.or_assoc, test_zero, flag]
  all_goals cases b <;> simp [bit64]


structure Picked (s t : State) (old fresh : Bool) : Prop where
  take : t.readReg64 .x22 = bit64 (fresh && !old)
  full : t.readReg64 .x23 = bit64 (old || (fresh && !old))
  pc : t.pc = s.pc + 8#64
  memory : t.mem = s.mem
  live : t.status = s.status
  stack : t.sp = s.sp
  saved : ∀ i : BitVec 5, 18#5 ≤ i → i < 31#5 → i ≠ 22#5 → i ≠ 23#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem pick_effect (s : State) (old fresh : Bool)
    (full : s.readReg64 .x23 = bit64 old) (usable : s.readReg64 .x22 = bit64 fresh) :
    Picked s (runDecoded pick s) old fresh := by
  change s.regs.regs 23#5 = bit64 old at full
  change s.regs.regs 22#5 = bit64 fresh at usable
  constructor
  all_goals try
    intro i lo hi h22 h23
    simp [pick,runDecoded,execInstWithSvc,execLogicalShift, evalLogical, State.writeReg,State.writeReg64,
      State.readReg64,State.advancePC,RegFile.read,RegFile.write,Reg.x22,Reg.x23,h22,h23]
  all_goals simp (config := {decide := true})
    [pick,runDecoded,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,
     State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,
     RegFile.write,BitVec.add_assoc,full,usable,(pick_bits old fresh).1,(pick_bits old fresh).2]

theorem pick_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (qualify true) s = decodedEvents (qualify true) t ∧
    decodedEvents (qualify false ++ pick) s = decodedEvents (qualify false ++ pick) t := by
  simp (config := {decide := true}) [qualify, pick, decodedEvents, instructionObservation,
    dataAccesses, execInstWithSvc, execAddSubImm, evalAddSub, shiftVal, shift64, State.readReg,
    State.writeReg, State.writeReg64, State.setPState, State.advancePC, BitVec.add_assoc, pc, sp,
    execLogicalShift, evalLogical, execCondSelect]

end Crypto.Secp256k1.Sign.ARM64
