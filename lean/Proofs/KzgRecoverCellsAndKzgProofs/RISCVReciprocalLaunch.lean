import Proofs.KzgRecoverCellsAndKzgProofs.RISCVReciprocalArgs

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Inverting
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)

variable {c : Context} {s t : CPU}

def launch (c : Context) (s : CPU) := Calls.entered (call) c.base (args c s)

def trace (c : Context) (s : CPU) :=
  observations (code) s ++
    [[Access.fetch (args c s).pc 4]]

structure Ready (c : Context) (s : CPU) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset)
  image : Installed c s
  rights : Grants c s

attribute [local irreducible] args

theorem Ready.path (h : Ready c s) : Path c s (trace c s) (launch c s) := by
  obtain ⟨keep,mem,pc,_⟩ := setup c s h.pc
  have initial : Path c s (observations (code) s) (args c s) := by
    unfold args
    exact replay (c := c) _ h.pc h.image h.rights
  have after := Blocks.sameImage h.image mem
  obtain ⟨fetch,grant,seen,out⟩ := Calls.call_replay (base := c.base) (args c s) (member)
    pc after.1.bytes after.2
  have step : Placed.Path .recover c.base (args c s)
      [(Calls.call (call)).accesses (args c s)]
      ((Calls.call (call)).step (args c s)) := .step fetch grant (.nil _)
  rw [seen,out] at step
  exact initial.append step

theorem Ready.paired (h : Ready c s) (k : Ready c t) :
    ∃ log, Path c s log (launch c s) ∧ Path c t log (launch c t) ∧ log.length ≤ 9 := by
  obtain ⟨ks,_,ps,_⟩ := setup c s h.pc
  obtain ⟨kt,_,pt,_⟩ := setup c t k.pc
  have same := same_log c s t (h.pc.trans k.pc.symm)
  have eq : trace c s = trace c t := by
    rw [trace,trace,same,ps,pt]
  refine ⟨_,h.path,eq.symm ▸ k.path,?_⟩
  exact of_decide_eq_true rfl

#print axioms Ready.path
#print axioms Ready.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Inverting
