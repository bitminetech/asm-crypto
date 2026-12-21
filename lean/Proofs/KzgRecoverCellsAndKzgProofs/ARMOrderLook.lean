import Proofs.KzgRecoverCellsAndKzgProofs.ARMOrderControl
import Proofs.KzgRecoverCellsAndKzgProofs.OrderSteps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Ascending
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending

open Crypto.BlsExpandMessageXmd.ARM64 (observations load)
open Crypto.ChaCha20.ARM64 (execute)

def Keep (s t : State) : Prop :=
  bank t = bank s ∧ t.mem = s.mem ∧ t.readReg64 .x25 = s.readReg64 .x25 ∧ t.status = s.status

def slot (s : State) := s.readReg64 .x20 + (s.readReg64 .x26 <<< 3)
def compared (s : State) := runDecoded (code .compare) s
def bad (s : State) := (s.mem.read64 (slot s)).toNat ≤
  (s.mem.read64 (slot s - 8#64)).toNat
instance (s : State) : Decidable (bad s) := by unfold bad; infer_instance

private theorem leFlags (a b : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat ≤ b.toNat) := by
  have z : (AddWithCarry64 a (~~~b) true).2.z = decide (a.toNat = b.toNat) := by
    change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
    rw [addWithCarry64_sub]
    apply Bool.eq_iff_iff.mpr
    simp [BitVec.sub_eq_iff_eq_add,BitVec.toNat_inj]
  rw [ConditionHolds,carry64_sub_ge,z]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem effect (s : State)
    (lo : s.mem.canRead (slot s - 8#64) 8 = true)
    (hi : s.mem.canRead (slot s) 8 = true) :
    let t := compared s
    Keep s t ∧ t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.pc = s.pc + (if bad s then 1080#64 else 20#64) := by
  simp [slot,BitVec.sub_eq_add_neg,BitVec.add_assoc,State.readReg64,RegFile.read] at lo hi
  simp (config := {decide := true}) [compared,Keep,bank,code,runDecoded,bad,slot,execInstWithSvc,
    execAddSubShift,execLdr,evalAddSub,addWithCarry64_add,shiftVal,shift64,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,State.setPC,
    State.setPState,RegFile.read,RegFile.write,BitVec.sub_eq_add_neg,BitVec.add_assoc,lo,hi,leFlags]
  all_goals split <;> repeat' constructor

#print axioms effect
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Ascending
