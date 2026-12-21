import Proofs.KzgRecoverCellsAndKzgProofs.ARMGapControl

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def Stable (s t : State) : Prop :=
  bank t = bank s ∧ t.readReg64 .x25 = s.readReg64 .x25 ∧ t.status = s.status

def Keep (s t : State) := Stable s t ∧ t.mem = s.mem ∧ t.readReg64 .x26 = s.readReg64 .x26 ∧ t.readReg64 .x15 = s.readReg64 .x15

def slot (s : State) := s.readReg64 .x20 + (s.readReg64 .x9 <<< 3)
def move (b : Block) (s : State) := runDecoded (code b) s
def blockLog (b : Block) (s : State) := decodedEvents (code b) s
def hit (s : State) := (s.mem.read64 (slot s)).toNat = (s.readReg64 .x26).toNat
instance (s : State) : Decidable (hit s) := by unfold hit; infer_instance

private theorem eqFlags (a b : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat = b.toNat) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [addWithCarry64_sub]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.sub_eq_iff_eq_add,BitVec.toNat_inj]

theorem effect (s : State) (hi : s.mem.canRead (slot s) 8 = true) :
    let t := move .find s
    Keep s t ∧ t.readReg64 .x9 = s.readReg64 .x9 ∧
    t.pc = s.pc + (if hit s then 32#64 else 12#64) := by
  simp [slot,State.readReg64,RegFile.read] at hi
  simp (config := {decide := true}) [move,Keep,Stable,bank,code,runDecoded,hit,slot,execInstWithSvc,
    execAddSubShift,execLdr,evalAddSub,shiftVal,shift64,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,State.setPC,
    State.setPState,RegFile.read,RegFile.write,BitVec.add_assoc,extendVal,hi,eqFlags]
  all_goals split <;> repeat' constructor

#print axioms effect
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
