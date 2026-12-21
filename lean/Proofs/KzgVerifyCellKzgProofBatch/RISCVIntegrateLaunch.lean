import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateArgs

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)

variable {c : Context} {b : Child} {s t : CPU}

def launch (c : Context) (b : Child) (s : CPU) := Calls.entered (call b) c.base s

def trace (_c : Context) (_b : Child) (s : CPU) :=
  [[Access.fetch s.pc 4]]

structure Site (c : Context) (b : Child) (s : CPU) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (call b).1
  image : Installed c s

theorem Site.path (h : Site c b s) : Path c s (trace c b s) (launch c b s) := by
  obtain ⟨fetch,grant,seen,out⟩ := Calls.call_replay (base := c.base) s (member b)
    h.pc h.image.1.bytes h.image.2
  have step : Placed.Path .verify c.base s [(Calls.call (call b)).accesses s]
      ((Calls.call (call b)).step s) := .step fetch grant (.nil _)
  rw [seen,out] at step
  exact step

theorem Site.paired (h : Site c b s) (g : Site c b t) :
    trace c b s = trace c b t := by
  rw [trace,trace,h.pc,g.pc]

#print axioms Site.path
#print axioms Site.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
