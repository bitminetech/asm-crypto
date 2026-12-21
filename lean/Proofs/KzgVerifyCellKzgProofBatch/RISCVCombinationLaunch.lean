import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationPrepare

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

def launch (c : Context) (k : Linear) (s : CPU) := Calls.entered (call k) c.base (args k s)

def trace (_c : Context) (k : Linear) (s : CPU) :=
  observations (code k) s ++
    [[Access.fetch (args k s).pc 4]]

def steps : Linear → Nat
  | .proofs => 15
  | .interpolant => 11
  | _ => 9

structure Start (c : Context) (k : Linear) (s : CPU) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset k)
  image : Installed c s
  rights : Grants c k s

attribute [local irreducible] args

theorem Start.atCall (h : Start c k s) :
    (args k s).pc = c.base + BitVec.ofNat 64 (call k).1 := by
  rw [(effect k s).2.1,before_pc,h.pc,BitVec.add_assoc,BitVec.add_assoc]
  cases k <;> rfl

theorem Start.path (h : Start c k s) : Path c s (trace c k s) (launch c k s) := by
  have pre : Path c s (observations (code k) s) (args k s) := by
    unfold args
    exact replay k s h.pc h.image h.rights
  have after := Blocks.keep pre h.image
  obtain ⟨fetch,grant,seen,out⟩ := Calls.call_replay (base := c.base) (args k s) (member k)
    h.atCall after.1.bytes after.2
  have step : Placed.Path .verify c.base (args k s)
      [(Calls.call (call k)).accesses (args k s)]
      ((Calls.call (call k)).step (args k s)) := .step fetch grant (.nil _)
  rw [seen,out] at step
  exact pre.append step

theorem Start.paired (h : Start c k s) (g : Start c k t)
    (sp : s.reg 2 = t.reg 2) (ptr : (before k s).reg 18 = (before k t).reg 18) :
    ∃ log, Path c s log (launch c k s) ∧ Path c t log (launch c k t) ∧ log.length = steps k := by
  have pc := h.pc.trans g.pc.symm
  have eq := same_trace k s t pc sp (by
    cases k
    · exact (initial_effect s).2.2.2.1.symm.trans (ptr.trans (initial_effect t).2.2.2.1)
    all_goals exact ptr)
  have same : trace c k s = trace c k t := by
    rw [trace,trace,eq,h.atCall,g.atCall]
  refine ⟨_,h.path,same.symm ▸ g.path,?_⟩
  cases k <;> rfl

#print axioms Start.atCall
#print axioms Start.path
#print axioms Start.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination
