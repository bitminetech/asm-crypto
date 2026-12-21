import Proofs.KzgRecoverCellsAndKzgProofs.X86ParseImpact

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4600000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Parse

open Crypto.Kzg.BlobToPoly.X86_64 (inputVector CellVerifierSite SerialResult outputs inputs outputArea stackArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge (fields)
open Crypto.BlsMillerLoop (Stack)
open Entrance (stack)
open Entrance.Blocks (Context Path)
open Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse (ParserGrant)
open Entrance.Rows
open CellRow (make)
open X86
open Crypto.X86_64 (byteView)

open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Entrance (bank Registers)

variable {c : Context} {l : Layout} {v : Input} {u s : Cpu} {k : Nat}

private theorem pre (c : Context) (s : Cpu) (live : s.ms = none) :
    let z := child c s
    z.regs.get .rbx = s.regs.get .rbx ∧
    z.regs.get .rbp = s.regs.get .rbp ∧
    z.regs.get .r12 = s.regs.get .r12 ∧
    z.regs.get .r13 = s.regs.get .r13 ∧
    z.regs.get .r14 = s.regs.get .r14 ∧
    z.regs.get .r15 = s.regs.get .r15 := by
  obtain ⟨_,_,_,_,_,_,_,b⟩ := arguments s live
  change bank (prepared s) = _ at b
  unfold bank at b
  rw [Registers.mk.injEq] at b
  simp (config := {decide := true}) [child,launched,Calls.entered,Regs.get_set_ne]
  exact b.2

theorem Start.saved (h : Start c l v u s k) (ok : Ready v)
    (lt : k < v.cells.size)
    (site : ParserGrant (target c.base) (child c s) c.auth) {z : Cpu} {events}
    (done : SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site) z events) :
    bank z = bank s ∧ z.ms = none := by
  have reg0 : z.regs.get .rbx = (child c s).regs.get .rbx := done.saved 0
  have reg1 : z.regs.get .rbp = (child c s).regs.get .rbp := done.saved 1
  have reg2 : z.regs.get .r12 = (child c s).regs.get .r12 := done.saved 2
  have reg3 : z.regs.get .r13 = (child c s).regs.get .r13 := done.saved 3
  have reg4 : z.regs.get .r14 = (child c s).regs.get .r14 := done.saved 4
  have reg5 : z.regs.get .r15 = (child c s).regs.get .r15 := done.saved 5
  have sp : z.regs.get .rsp = (child c s).regs.get .rsp + 8#64 := done.stack
  rw [h.enter.2.1,Stack.child,Entrance.stack,BitVec.sub_add_cancel] at sp
  obtain ⟨b,p,j,r,o,n⟩ := pre c s h.body.live
  refine ⟨?_,done.live⟩
  unfold bank
  rw [Registers.mk.injEq]
  exact ⟨sp.trans h.bindings.sp.symm,reg0.trans b,reg1.trans p,reg2.trans j,reg3.trans r,
    reg4.trans o,reg5.trans n⟩

#print axioms Start.saved
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Parse
