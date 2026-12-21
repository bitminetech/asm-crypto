import Proofs.KzgVerifyCellKzgProofBatch.ARMEnter

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance
open CountChecks (Frame frame)
open Crypto.KzgVerifyCellKzgProofBatch.Image
open Crypto.Kzg.BatchResult (required)
open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Keccak256.ARM64 (decodeChunk)

def advance : Instr := .addSubImm .W64 .ADD .x24 .x24 8 false

theorem image :
    ((arm64Instructions.drop 21).take 1).mapM decodeChunk = some [advance] := by
  decide +kernel

def next (s : State) := runDecoded [advance] (runDecoded guardOps s)

theorem guard_frame (s : State) (read : s.mem.canRead (s.readReg64 .x24) 8 = true) :
    frame (runDecoded guardOps s) = frame s := by
  change frame (execute capacityBranch (execute compareSize (execute amount
    (execute scale (execute loadSize s))))) = frame s
  rw [capacity_effect,amount_effect,scaled,load_size s read]
  unfold frame
  congr 1
  funext k
  cases k <;> rfl

private theorem advanced (s : State) :
    (runDecoded [advance] s).pc = s.pc + 4#64 ∧
    frame (runDecoded [advance] s) = {frame s with work := (frame s).work + 8} := by
  have step : runDecoded [advance] s =
      (s.writeReg64 .x24 (s.readReg64 .x24 + 8#64)).advancePC := by
    simp (config := {decide := true}) [runDecoded,advance,addWithCarry64_add,execAddSubImm,
      evalAddSub,execInstWithSvc,State.writeReg,State.readReg]
  rw [step]
  refine ⟨rfl,?_⟩
  unfold frame
  congr 1
  funext k
  cases k <;> rfl

theorem next_effect (s : State) (fit : CountFits (s.readReg64 .x26))
    (enough : required (s.readReg64 .x26).toNat ≤ (capacity s).toNat)
    (read : s.mem.canRead (s.readReg64 .x24) 8 = true) :
    (next s).pc = s.pc + 24#64 ∧
    frame (next s) = {frame s with work := (frame s).work + 8} := by
  obtain ⟨pc,_⟩ := guard_effect s fit read
  obtain ⟨pos,fr⟩ := advanced (runDecoded guardOps s)
  rw [guard_frame s read] at fr
  refine ⟨?_,fr⟩
  rw [next,pos,pc,if_neg (Nat.not_lt_of_le enough),BitVec.add_assoc]
  rfl

#print axioms image
#print axioms next_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance
