import Proofs.KzgRecoverCellsAndKzgProofs.RISCVRowArgs

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows

open Blocks (Context Installed Path)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (execute observations)

def prepared (s : CPU) := execute (code .args) s

def launched (c : Context) (s : CPU) :=
  Calls.entered call c.base (prepared s)

def launchLog (_c : Context) (s : CPU) :=
  observations (code .args) s ++ [[Access.fetch (prepared s).pc 4]]

structure Body (c : Context) (s : CPU) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset .args)
  image : Installed c s
  grants : Grants c .args s

variable {c : Context} {s t : CPU}

theorem Body.pcAtCall (h : Body c s) :
    (prepared s).pc = c.base + BitVec.ofNat 64 call.1 := by
  rw [prepared,(arguments s).2.2.2.1,h.pc,BitVec.add_assoc]
  rfl

theorem Body.stack (_h : Body c s) :
    (prepared s).reg 2 = s.reg 2 :=
  (arguments s).2.2.2.2.1

theorem Body.run (h : Body c s) :
    Path c s (launchLog c s) (launched c s) := by
  have head := replay .args s h.pc h.image h.grants
  have image := Blocks.keep head h.image
  obtain ⟨fetch,grant,seen,out⟩ := Calls.call_replay (base := c.base) (prepared s) (member)
    h.pcAtCall image.1.bytes image.2
  have tail : Placed.Path .recover c.base (prepared s)
      [(Calls.call call).accesses (prepared s)]
      ((Calls.call call).step (prepared s)) := .step fetch grant (.nil _)
  rw [seen,out] at tail
  exact head.append tail

#print axioms Body.pcAtCall
#print axioms Body.run
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
