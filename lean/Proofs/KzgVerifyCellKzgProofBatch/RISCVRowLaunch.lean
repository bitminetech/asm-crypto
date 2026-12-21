import Proofs.KzgVerifyCellKzgProofBatch.RISCVRowArgs

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows

open Blocks (Context Installed Path)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (execute observations)

def prepared (r : Rows) (s : CPU) := execute (args r) s

def launched (c : Context) (r : Rows) (s : CPU) :=
  Calls.entered (call r) c.base (prepared r s)

def launchLog (_c : Context) (r : Rows) (s : CPU) :=
  observations (args r) s ++ [[Access.fetch (prepared r s).pc 4]]

structure Body (c : Context) (r : Rows) (s : CPU) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (bodyStart r)
  image : Installed c s
  grants : Grants c r .args s

variable {c : Context} {r : Rows} {s t : CPU}

theorem Body.pcAtCall (h : Body c r s) :
    (prepared r s).pc = c.base + BitVec.ofNat 64 (call r).1 := by
  rw [prepared,(arguments r s).2.2.2.1,h.pc,BitVec.add_assoc]
  cases r <;> rfl

theorem Body.stack (_h : Body c r s) :
    (prepared r s).reg 2 = s.reg 2 :=
  (arguments r s).2.2.2.2.1

theorem Body.run (h : Body c r s) :
    Path c s (launchLog c r s) (launched c r s) := by
  have head := replay r .args s h.pc h.image h.grants
  have image := Blocks.keep head h.image
  obtain ⟨fetch,grant,seen,out⟩ := Calls.call_replay (base := c.base) (prepared r s) (member r)
    h.pcAtCall image.1.bytes image.2
  have tail : Placed.Path .verify c.base (prepared r s)
      [(Calls.call (call r)).accesses (prepared r s)]
      ((Calls.call (call r)).step (prepared r s)) := .step fetch grant (.nil _)
  rw [seen,out] at tail
  exact head.append tail

#print axioms Body.pcAtCall
#print axioms Body.run
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows
