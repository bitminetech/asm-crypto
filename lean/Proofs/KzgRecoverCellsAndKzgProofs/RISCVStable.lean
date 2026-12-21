import Proofs.KzgRecoverCellsAndKzgProofs.RISCVEntryPath

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.Kzg.BatchImages.RISCV64
open Crypto.RISCV64 (Instruction)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (li ins br lift)
open Gate
open Range (low high)
variable {l : Layout} {v : Input} {s : CPU} {c : Context}

def held (s : CPU) := (bank s,s.reg 23)

private theorem preserved (s : CPU) :
    held (execute low s) = held s ∧ held (execute high s) = held s := by
  simp (config := {decide := true}) [held,bank,low,high,execute,li,ins,lift,br,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.reg,CPU.put,CPU.advance]
  all_goals split <;> split <;> simp

theorem stable {base ptr} (_h : Gate.Entry v base ptr s) : held (runChecks s) = held s := by
  have eq : held (first s) = held s := by
    rw [first,Lengths.effect]
    simp (config := {decide := true}) [held,bank,CPU.reg,CPU.put]
  dsimp only [runChecks,Range.run]
  split
  · split <;> simp only [(preserved _).2,(preserved _).1,eq]
  exact eq

attribute [local irreducible] pending

theorem Dispatch.args (h : Dispatch c l v s) :
    bank (screened s) = workArgs l s ∧
    ((screened s).reg 23).toNat = v.indices.length ∧
    (screened s).mem = stackMemory s := by
  obtain ⟨_,b,n,m⟩ := h.entry.checked h.enough
  have g := h.stage.entry
  unfold screened
  have eq := Prod.mk.inj (stable g)
  refine ⟨eq.1.trans b,?_,(result g).2.trans m⟩
  · exact (congrArg BitVec.toNat eq.2).trans n

#print axioms stable
#print axioms Dispatch.args
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
