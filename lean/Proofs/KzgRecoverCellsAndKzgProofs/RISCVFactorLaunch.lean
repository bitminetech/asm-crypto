import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFactorArgs

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.FactorCall
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)

variable {c : Context} {b : Step} {s t : CPU}

def launch (c : Context) (b : Step) (s : CPU) := Calls.entered (call b) c.base (args c b s)

def trace (c : Context) (b : Step) (s : CPU) :=
  observations (code b) s ++
    [[Access.fetch (args c b s).pc 4]]

structure Ready (c : Context) (b : Step) (s : CPU) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset b)
  image : Installed c s
  rights : Grants c b s

attribute [local irreducible] args

theorem Ready.path (h : Ready c b s) : Path c s (trace c b s) (launch c b s) := by
  obtain ⟨keep,mem,pc,_⟩ := setup c b s h.pc
  have initial : Path c s (observations (code b) s) (args c b s) := by
    unfold args
    exact replay (c := c) b _ h.pc h.image h.rights
  have after := Blocks.sameImage h.image mem
  obtain ⟨fetch,grant,seen,out⟩ := Calls.call_replay (base := c.base) (args c b s) (member b)
    pc after.1.bytes after.2
  have step : Placed.Path .recover c.base (args c b s)
      [(Calls.call (call b)).accesses (args c b s)]
      ((Calls.call (call b)).step (args c b s)) := .step fetch grant (.nil _)
  rw [seen,out] at step
  exact initial.append step

theorem Ready.paired (h : Ready c b s) (k : Ready c b t) :
    ∃ log, Path c s log (launch c b s) ∧ Path c t log (launch c b t) ∧ log.length ≤ 9 := by
  obtain ⟨ks,_,ps,_⟩ := setup c b s h.pc
  obtain ⟨kt,_,pt,_⟩ := setup c b t k.pc
  have same := same_log c b s t (h.pc.trans k.pc.symm)
  have eq : trace c b s = trace c b t := by
    rw [trace,trace,same,ps,pt]
  refine ⟨_,h.path,eq.symm ▸ k.path,?_⟩
  cases b
  · exact (by decide : 9 ≤ 9)
  · exact (by decide : 7 ≤ 9)
  · exact (by decide : 6 ≤ 9)
  · exact (by decide : 5 ≤ 9)

#print axioms Ready.path
#print axioms Ready.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.FactorCall
