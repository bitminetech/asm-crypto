import Proofs.KzgBatchImages.WordCapacity
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCode
import Proofs.KzgRecoverCellsAndKzgProofs.ARMCode
import Proofs.KzgVerifyBlobKzgProof.ARMGate

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

namespace Crypto.Kzg.BatchImages.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Kzg.BatchResult (required)

def capacityBranch (delta : BitVec 64) : Instr := .bCond .CC delta

def compareSize : Instr := .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0

theorem capacity_effect (delta : BitVec 64) (s : State) :
    execute (capacityBranch delta) (execute compareSize s) =
      (s.setPState (AddWithCarry64 (s.readReg64 .x10) (~~~s.readReg64 .x9) true).2).setPC
        (s.pc + if (s.readReg64 .x9).toNat ≤ (s.readReg64 .x10).toNat then 8#64 else 4#64 + delta) := by
  let flags := (AddWithCarry64 (s.readReg64 .x10) (~~~s.readReg64 .x9) true).2
  have carry : flags.c = decide ((s.readReg64 .x9).toNat ≤ (s.readReg64 .x10).toNat) := carry64_sub_ge _ _
  let cmp : Instr := .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0
  have compare : execute cmp s = (s.setPState flags).advancePC := by
    change ((s.writeReg64 .xzr
      (AddWithCarry64 (s.readReg64 .x10) (~~~shiftVal .W64 (s.readReg64 .x9) .LSL 0) true).1).setPState
      (AddWithCarry64 (s.readReg64 .x10) (~~~shiftVal .W64 (s.readReg64 .x9) .LSL 0) true).2).advancePC = _
    rw [show shiftVal .W64 (s.readReg64 .x9) .LSL 0 = s.readReg64 .x9 by simp [shiftVal, shift64]]
    rfl
  change execute (.bCond .CC delta) (execute cmp s) = _
  rw [compare]
  change (if !flags.c then (s.setPState flags).setPC (s.pc + 4#64 + delta) else
    (s.setPState flags).setPC (s.pc + 4#64 + 4#64)) = _
  rw [carry]
  by_cases ok : (s.readReg64 .x9).toNat ≤ (s.readReg64 .x10).toNat <;>
    simp only [ok, decide_true, decide_false, Bool.not_true,Bool.not_false,if_true, if_false, Bool.false_eq_true, BitVec.add_assoc] <;> rfl


def count (s : State) (blob : Bool) := if blob then s.readReg64 .x25 else 0#64
def capacity (s : State) (blob : Bool) := s.mem.read64 (s.readReg64 (if blob then .x23 else .x22))

def scale (blob : Bool) : Instr := .bitfield .W64 .UBFM .x9 (if blob then .x25 else .xzr) 51 50
def amount : Instr := .addSubImm .W64 .ADD .x9 .x9 512 true
def loadSize (blob : Bool) : Instr := .ldr .W64 .X64 false .x10 (.Offset (if blob then .x23 else .x22) 0)
def guardOps (blob : Bool) := [scale blob, amount, loadSize blob, compareSize,
  capacityBranch (if blob then 1400 else 1036)]

theorem guard_image :
    ((KzgVerifyBlobKzgProofBatch.Image.arm64Instructions.drop 12).take 5).mapM decodeChunk = some (guardOps true) ∧
    ((KzgRecoverCellsAndKzgProofs.Image.arm64Instructions.drop 13).take 5).mapM decodeChunk = some (guardOps false) := by
  decide +kernel

theorem load_size (s : State) (blob : Bool)
    (read : s.mem.canRead (s.readReg64 (if blob then .x23 else .x22)) 8 = true) :
    execute (loadSize blob) s = (s.writeReg64 .x10 (capacity s blob)).advancePC := by
  cases blob
  · have grant : s.mem.canRead (s.regs.read 22#5) 8 = true := read
    simp [loadSize, capacity, execute, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, State.writeReg, State.readReg64, State.writeReg64,
      State.advancePC, MemWidth.bytes, Memory.readSized, grant]
  · exact Crypto.Kzg.VerifyBlobKzgProof.ARM64.load_size s read

theorem scaled (s : State) (blob : Bool) :
    execute (scale blob) s = (s.writeReg64 .x9 (count s blob <<< 13)).advancePC := by
  cases blob <;> rfl

theorem amount_effect (s : State) :
    execute amount s = (s.writeReg64 .x9 (s.readReg64 .x9 + 2097152#64)).advancePC := by
  simp (config := {decide := true}) [amount, execute, addWithCarry64_add, execAddSubImm,
    evalAddSub, execInstWithSvc, State.writeReg, State.readReg]

private theorem select (s : State) (blob : Bool)
    (read : s.mem.canRead (s.readReg64 (if blob then .x23 else .x22)) 8 = true) :
    let v := execute (loadSize blob) (execute amount (execute (scale blob) s))
    v.readReg64 .x9 = (count s blob <<< 13) + 2097152#64 ∧
    v.readReg64 .x10 = capacity s blob ∧ v.pc = s.pc + 12#64 ∧
    v.mem = s.mem ∧ v.status = s.status := by
  let u := execute amount (execute (scale blob) s)
  have grant : u.mem.canRead (u.readReg64 (if blob then .x23 else .x22)) 8 = true := by
    unfold u
    rw [amount_effect, scaled]
    cases blob <;> exact read
  dsimp only
  unfold u at grant
  rw [load_size _ _ grant, amount_effect, scaled]
  cases blob <;> exact ⟨rfl, rfl, by simp [State.advancePC, BitVec.add_assoc], rfl, rfl⟩

private theorem finish (s u : State) (blob : Bool) (needed : BitVec 64)
    (a : u.readReg64 .x9 = needed)
    (b : u.readReg64 .x10 = capacity s blob) (c : u.pc = s.pc + 12#64)
    (d : u.mem = s.mem) (e : u.status = s.status) :
    let t := execute (capacityBranch (if blob then 1400 else 1036)) (execute compareSize u)
    t.pc = s.pc + (if (capacity s blob).toNat < needed.toNat
      then (if blob then 1416#64 else 1052#64) else 20#64) ∧
    t.mem = s.mem ∧ t.status = s.status := by
  dsimp only
  rw [capacity_effect, a, b, c]
  refine ⟨?_, d, e⟩
  by_cases short : (capacity s blob).toNat < needed.toNat
  · rw [if_neg (Nat.not_le.mpr short), if_pos short, BitVec.add_assoc]
    cases blob <;> rfl
  · rw [if_pos (Nat.le_of_not_lt short), if_neg short, BitVec.add_assoc]
    rfl

theorem guard_effect (s : State) (blob : Bool) (fits : BlobCount (count s blob))
    (read : s.mem.canRead (s.readReg64 (if blob then .x23 else .x22)) 8 = true) :
    let t := runDecoded (guardOps blob) s
    t.pc = s.pc + (if (capacity s blob).toNat < required (count s blob).toNat
      then (if blob then 1416#64 else 1052#64) else 20#64) ∧
    t.mem = s.mem ∧ t.status = s.status := by
  dsimp only
  obtain ⟨a,b,c,d,e⟩ := select s blob read
  rw [← required_word _ fits]
  exact finish s _ blob _ a b c d e

#print axioms guard_image
#print axioms guard_effect

end Crypto.Kzg.BatchImages.ARM64
