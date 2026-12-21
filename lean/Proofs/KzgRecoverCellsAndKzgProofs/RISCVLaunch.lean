import Proofs.KzgRecoverCellsAndKzgProofs.RISCVIndexReturn

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Kzg.BatchImages.IndexCheck.RISCV64 (site dispatch target)
open Crypto.Kzg.BatchResult (required)
open Crypto.RISCV64 (CPU Access)

structure Launch (c : Context) (l : Layout) (v : Input) (s : CPU) : Prop extends Dispatch c l v s where
  pointers : Allowed c .pointers (screened s)

def invoked (s : CPU) (v : Input) := child v s (beforeCall s)

def callLog (s : CPU) :=
  [[Access.fetch (beforeCall s).pc 4]]

def pointerLog (s : CPU) := Crypto.Poly1305.RISCV64.observations (code .pointers) (screened s)
def prefixLog (s : CPU) := screenLog s ++ pointerLog s
def launchLog (s : CPU) := prefixLog s ++ callLog s

variable {c : Context} {l : Layout} {v : Input} {s t : CPU}

theorem Launch.prepared (d : Launch c l v s) : Prepared l v s (beforeCall s) :=
  d.toDispatch.prepare

private theorem callPath (d : Launch c l v s) (t : CPU) (p : Prepared l v s t)
    (image : Installed c t) :
    Path c t [[Access.fetch t.pc 4]] (child v s t) := by
  have pc := p.pc
  rw [d.loaded.pc] at pc
  unfold child
  rw [d.loaded.pc]
  have member : site (.recover v) ∈ Calls.calls .recover := (dispatch (.recover v) c.base).1
  obtain ⟨fetch,grant,seen,out⟩ := Calls.call_replay (base := c.base) t member pc
    image.1.bytes image.2
  have path : Placed.Path .recover c.base t [(Calls.call (site (.recover v))).accesses t]
      ((Calls.call (site (.recover v))).step t) := .step fetch grant (.nil _)
  rwa [seen,out] at path

theorem Launch.run (d : Launch c l v s) : Path c s (launchLog s) (invoked s v) := by
  obtain ⟨initial,pos⟩ := d.screen
  rw [d.proceed] at pos
  have path := initial.append (step .pointers pos (keep initial d.loaded.image) d.pointers)
  exact path.append (callPath d _ d.prepared (keep path d.loaded.image))

#print axioms Launch.run
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
