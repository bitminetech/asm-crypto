import Proofs.KzgRecoverCellsAndKzgProofs.RISCVScatterBranch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scatter
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter (target targetBase index fits Write)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : CPU} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

open Crypto.RISCV64 (Instruction)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (li ins lift)

theorem beginLoop (h : Clear.Empty c l v u ys s) :
    Cursor c l v u ys 0 (move .init s) ∧ At c .test (move .init s) := by
  have fr : Stage c l v u ys 0 s := ⟨h.toParsed,h.image,h.base,h.roots,h.values⟩
  have eq : Stable s (move .init s) ∧ (move .init s).reg 24 = 0 ∧
      (move .init s).pc = s.pc + 2#64 := by
    simp (config := {decide := true}) [Stable,bank,move,code,execute,li,ins,lift,
      Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step,CPU.reg,CPU.put,CPU.advance]
  refine ⟨⟨fr.same eq.1,by rw [eq.2.1]; rfl⟩,?_⟩
  rw [At,eq.2.2,h.pc,BitVec.add_assoc]
  rfl

theorem start_trace (s t : CPU) (pc : s.pc = t.pc) :
    blockLog .init s = blockLog .init t := by
  simp (config := {decide := true}) [blockLog,code,observations,pc,li,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses]

#print axioms beginLoop
#print axioms start_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scatter
