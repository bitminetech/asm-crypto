import Proofs.KzgRecoverCellsAndKzgProofs.RISCVParseImpact

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4600000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Parse

open Crypto.Kzg.BlobToPoly.RISCV64 (inputVector CellVerifierSite SerialResult outputs inputs outputArea stackArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge (fields)
open Crypto.BlsMillerLoop (Stack)
open Entrance (stack)
open Entrance.Blocks (Context Path)
open Entrance.Rows
open CellRow (make)
open Crypto.RISCV64 (CPU)

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Entrance (bank Registers)

variable {c : Context} {l : Layout} {v : Input} {u s : CPU} {k : Nat}

private theorem pre (c : Context) (s : CPU) :
    let z := child c s
    bank z = bank s ∧ z.reg 23 = s.reg 23 ∧ z.reg 24 = s.reg 24 := by
  obtain ⟨_,_,_,_,_,_,j,b,i⟩ := arguments s
  change bank (prepared s) = _ at b
  have eq : bank (child c s) = bank (prepared s) ∧
      (child c s).reg 23 = (prepared s).reg 23 ∧
      (child c s).reg 24 = (prepared s).reg 24 := by
    simp (config := {decide := true}) [bank,child,launched,Calls.entered,CPU.reg,CPU.put]
  exact ⟨eq.1.trans b,eq.2.1.trans i,eq.2.2.trans j⟩

theorem Start.saved (h : Start c l v u s k) (ok : Ready v)
    (lt : k < v.cells.size)
    (site : CellVerifierSite (target c.base) (child c s)) {z : CPU} {events}
    (done : SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site) z events) :
    bank z = bank s ∧ z.reg 23 = s.reg 23 ∧ z.reg 24 = s.reg 24 := by
  have reg0 : z.reg 9 = (child c s).reg 9 := done.saved 2
  have reg1 : z.reg 18 = (child c s).reg 18 := done.saved 3
  have reg2 : z.reg 19 = (child c s).reg 19 := done.saved 4
  have reg3 : z.reg 20 = (child c s).reg 20 := done.saved 5
  have reg4 : z.reg 21 = (child c s).reg 21 := done.saved 6
  have reg5 : z.reg 22 = (child c s).reg 22 := done.saved 7
  have reg6 : z.reg 23 = (child c s).reg 23 := done.saved 8
  have reg7 : z.reg 24 = (child c s).reg 24 := done.saved 9
  have start := pre c s
  refine ⟨Eq.trans ?_ start.1,reg6.trans start.2.1,reg7.trans start.2.2⟩
  unfold bank
  rw [Registers.mk.injEq]
  exact ⟨done.stack,reg0,reg1,reg2,reg3,reg4,reg5⟩

#print axioms Start.saved
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Parse
