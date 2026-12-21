import Proofs.KzgVerifyCellKzgProofBatch.X86Enter
import Proofs.BlsXmd.X86Operations

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance
open CountChecks (Frame frame)
open Crypto.KzgVerifyCellKzgProofBatch.Image
open Crypto.Kzg.BatchResult (required)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.BlsXmd.X86_64 (addRI)

def advance : Instr := ⟨.bin .add .q (.reg .r15) (.imm 8),4⟩

theorem image :
    ((x86Instructions.drop 20).take 1).mapM decodeChunk = some [advance] ∧
    ((x86ADXInstructions.drop 20).take 1).mapM decodeChunk = some [advance] := by
  decide +kernel

def next (s : Cpu) := execute [advance] (execute guardOps s)

theorem guard_frame (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 2301#64) = true) :
    frame (execute guardOps s) = frame s := by
  simp only [guardOps,execute,List.foldl_cons,List.foldl_nil]
  rw [loadSize, step_mov_reg_mem _ _ _ live rfl, scale, step_shift_reg_nonzero .shr .q _ _
    (by exact live) (by decide), amount, lea_reg _ _ _ _ _ (by exact live), compare_size _ (by exact live),
    capacityBranch, step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc]; exact target)]
  split <;> unfold frame <;> congr 1 <;> funext k <;> cases k <;> rfl

private theorem advanced (s : Cpu) (live : s.ms = none) :
    (execute [advance] s).rip = s.rip + 4#64 ∧
    frame (execute [advance] s) = {frame s with work := (frame s).work + 8} := by
  simp only [execute,List.foldl_cons,List.foldl_nil,advance,addRI _ _ _ _ live]
  refine ⟨trivial,?_⟩
  unfold frame
  congr 1
  funext k
  cases k <;> rfl

theorem next_effect (s : Cpu) (fit : CountFits (s.regs.get .rax))
    (enough : required (s.regs.get .rax).toNat ≤ (capacity s).toNat)
    (live : s.ms = none) (target : canonical (s.rip + 2301#64) = true) :
    (next s).rip = s.rip + 27#64 ∧
    frame (next s) = {frame s with work := (frame s).work + 8} := by
  obtain ⟨pc,_,ok⟩ := guard_effect s live fit target
  obtain ⟨pos,fr⟩ := advanced (execute guardOps s) ok
  rw [guard_frame s live target] at fr
  refine ⟨?_,fr⟩
  rw [next,pos,pc,if_neg (Nat.not_lt_of_le enough),BitVec.add_assoc]
  rfl

#print axioms image
#print axioms next_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance
