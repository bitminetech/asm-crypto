import Proofs.KzgVerifyCellKzgProofBatch.ARMCode
import Proofs.KzgVerifyCellKzgProofBatch.Capacity
import Proofs.KzgVerifyBlobKzgProof.ARMGate

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.KzgVerifyCellKzgProofBatch.Image (arm64Instructions)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Kzg.BatchResult (required)

def capacityBranch : Instr := .bCond .CC 1792

def compareSize : Instr := .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0

theorem capacity_effect (s : State) :
    execute capacityBranch (execute compareSize s) =
      (s.setPState (AddWithCarry64 (s.readReg64 .x10) (~~~s.readReg64 .x9) true).2).setPC
        (s.pc + if (s.readReg64 .x9).toNat ≤ (s.readReg64 .x10).toNat then 8#64 else 1796#64) := by
  let flags := (AddWithCarry64 (s.readReg64 .x10) (~~~s.readReg64 .x9) true).2
  have carry : flags.c = decide ((s.readReg64 .x9).toNat ≤ (s.readReg64 .x10).toNat) := carry64_sub_ge _ _
  let cmp : Instr := .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0
  have compare : execute cmp s = (s.setPState flags).advancePC := by
    change ((s.writeReg64 .xzr
      (AddWithCarry64 (s.readReg64 .x10) (~~~shiftVal .W64 (s.readReg64 .x9) .LSL 0) true).1).setPState
      (AddWithCarry64 (s.readReg64 .x10) (~~~shiftVal .W64 (s.readReg64 .x9) .LSL 0) true).2).advancePC = _
    rw [show shiftVal .W64 (s.readReg64 .x9) .LSL 0 = s.readReg64 .x9 by simp [shiftVal, shift64]]
    rfl
  change execute (.bCond .CC 1792) (execute cmp s) = _
  rw [compare]
  change (if !flags.c then (s.setPState flags).setPC (s.pc + 4#64 + 1792#64) else
    (s.setPState flags).setPC (s.pc + 4#64 + 4#64)) = _
  rw [carry]
  by_cases ok : (s.readReg64 .x9).toNat ≤ (s.readReg64 .x10).toNat <;>
    simp only [ok, decide_true, decide_false, Bool.not_true,Bool.not_false,if_true, if_false, Bool.false_eq_true, BitVec.add_assoc] <;> rfl


def loadSize : Instr := .ldr .W64 .X64 false .x10 (.Offset .x24 0)

theorem load_size (s : State) (read : s.mem.canRead (s.readReg64 .x24) 8 = true) :
    execute loadSize s = (s.writeReg64 .x10 (s.mem.read64 (s.readReg64 .x24))).advancePC := by
  have grant : s.mem.canRead (s.regs.read 24#5) 8 = true := read
  simp [loadSize, execute, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, State.writeReg, State.readReg64,
    State.writeReg64, State.advancePC, MemWidth.bytes, Memory.readSized,grant]


def scale : Instr := .bitfield .W64 .UBFM .x10 .x10 13 63
def amount : Instr := .addSubImm .W64 .ADD .x9 .x26 256 false

def guardOps := [loadSize, scale, amount, compareSize, capacityBranch]

theorem guard_image :
    ((arm64Instructions.drop 16).take 5).mapM decodeChunk = some guardOps := by decide +kernel

theorem scaled (s : State) :
    execute scale s = (s.writeReg64 .x10 (s.readReg64 .x10 >>> 13)).advancePC := rfl

theorem amount_effect (s : State) :
    execute amount s = (s.writeReg64 .x9 (s.readReg64 .x26 + 256#64)).advancePC := by
  simp (config := {decide := true}) [amount, execute, addWithCarry64_add, execAddSubImm,
    evalAddSub, execInstWithSvc, State.writeReg, State.readReg]

def capacity (s : State) := s.mem.read64 (s.readReg64 .x24)

theorem guard_effect (s : State) (fits : CountFits (s.readReg64 .x26))
    (read : s.mem.canRead (s.readReg64 .x24) 8 = true) :
    let t := runDecoded guardOps s
    t.pc = s.pc + (if (capacity s).toNat < required (s.readReg64 .x26).toNat then 1808#64 else 20#64) ∧
    t.mem = s.mem ∧ t.status = s.status := by
  have test := capacity_test (capacity s) (s.readReg64 .x26) fits
  change (execute capacityBranch (execute compareSize (execute amount (execute scale
    (execute loadSize s))))).pc = _ ∧ _
  rw [capacity_effect, amount_effect, scaled, load_size s read]
  have mem : (runDecoded guardOps s).mem = s.mem ∧ (runDecoded guardOps s).status = s.status := by
    let t := execute capacityBranch (execute compareSize (execute amount (execute scale (execute loadSize s))))
    change t.mem = _ ∧ t.status = _
    unfold t
    rw [capacity_effect, amount_effect, scaled, load_size s read]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, mem⟩
  simp only [← test]
  simp (config := {decide := true}) [State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
    State.advancePC, State.setPC, State.setPState, capacity, BitVec.add_assoc]
  split <;> split <;> first | rfl | omega

#print axioms guard_image
#print axioms guard_effect

end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64
