import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationSite

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination
open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.RISCV64 (Access)

variable {c : Context} {k : Linear} {s t : CPU} {v : Input} {l : Layout} {a : Values}

open Crypto.Kzg.G1Lincomb.RISCV64 (Rom Events)
open Linear (Header)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)

variable {rom : Rom} {u w : CPU} {z : Header} {log : Events}
    {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

attribute [local irreducible] args before

theorem Site.returned (j : Site c rom k l v a z u s) (h : Child.Run j.child log t) :
    t.pc = CellRoutine.link 4 (call k) c.base ∧ t.reg 2 = s.reg 2 := by
  obtain ⟨atStack,_,link⟩ := j.setup.launched
  have ret := h.returned
  refine ⟨ret.pc.trans link,?_⟩
  exact ret.stack.trans (atStack.trans j.setup.sp.symm)

private theorem call_regs (k : Linear) (c : Context) (m : CPU) :
    Arrays.Keep m (Calls.entered (call k) c.base m) := by
  simp (config := {decide := true}) [Calls.entered,Arrays.Keep,CPU.reg,CPU.put]

theorem Site.saved (j : Site c rom k l v a z u s) (h : Child.Run j.child log t) :
    Arrays.Keep (before k s) t := by
  have ret := h.returned
  have prior := (effect k s).1
  refine prior.trans ((call_regs k c (args k s)).trans ?_)
  exact ⟨ret.stack,ret.saved 2,ret.saved 3,ret.saved 4,ret.saved 5,
    ret.saved 6,ret.saved 7,ret.saved 8,ret.saved 9⟩

#print axioms Site.returned
#print axioms Site.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination
