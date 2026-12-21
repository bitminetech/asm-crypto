import Proofs.KzgRecoverCellsAndKzgProofs.X86ScatterBranch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scatter
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter (target targetBase index fits Write)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)
open Crypto.X86_64 (byteView byteView_read64)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : Cpu} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses)

theorem beginLoop (h : Clear.Empty c l v u ys s) :
    Cursor c l v u ys 0 (move .init s) ∧ At c .test (move .init s) := by
  have fr : Stage c l v u ys 0 s := ⟨h.toParsed,h.image,h.df,h.roots,h.values⟩
  have eq : Stable s (move .init s) ∧ (move .init s).regs.get .rdx = 0 ∧
      (move .init s).rip = s.rip + 2#64 := by
    simp only [move,code,execute,List.foldl_cons,List.foldl_nil]
    rw [step_xor_reg_reg _ _ _ h.live]
    simp (config := {decide := true}) [Stable,bank,Regs.get_set_ne,Flags.logic,Flags.fromResult,
      Value.trunc,Value.writeView,Size.mask]
  refine ⟨⟨fr.same eq.1,by rw [eq.2.1]; rfl⟩,?_⟩
  rw [At,eq.2.2,h.pc,BitVec.add_assoc]
  rfl

theorem start_trace (s t : Cpu) (pc : s.rip = t.rip) :
    blockLog .init s = blockLog .init t := by
  simp (config := {decide := true}) [blockLog,code,rangeEvents,pc,localAccesses,dataAccesses,operandAccess]

#print axioms beginLoop
#print axioms start_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scatter
