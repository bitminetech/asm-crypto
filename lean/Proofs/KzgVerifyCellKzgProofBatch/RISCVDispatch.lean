import Proofs.KzgVerifyCellKzgProofBatch.RISCVLaunch

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Blocks

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Kzg.BatchImages.IndexCheck.RISCV64 (site dispatch target)
open Crypto.Kzg.BatchResult (required)
open Crypto.RISCV64 (CPU Access)

structure Dispatch (c : Context) (l : Layout) (v : Input) (s : CPU) : Prop where
  entry : Entry l v s
  loaded : Loaded c s
  space : required v.commitments.size ≤ v.capacity
  matched : Counts.Matches v
  grants : Grants c s
  pointers : Allowed c .pointers (compared s).1

def invoked (s : CPU) (v : Input) := child v s (beforeCall s)

def callLog (s : CPU) :=
  [[Access.fetch (beforeCall s).pc 4]]

def launchLog (s : CPU) := prefixLog s ++ callLog s

variable {c : Context} {l : Layout} {v : Input} {s t : CPU}

theorem Dispatch.prepared (d : Dispatch c l v s) : Prepared l v s (beforeCall s) :=
  d.entry.prepare d.space d.matched

private theorem callPath (d : Dispatch c l v s) (t : CPU) (p : Prepared l v s t)
    (image : Installed c t) :
    Path c t [[Access.fetch t.pc 4]] (child v s t) := by
  have pc := p.pc
  rw [d.loaded.pc] at pc
  unfold child
  rw [d.loaded.pc]
  have member : site (.cell v) ∈ Calls.calls .verify := (dispatch (.cell v) c.base).1
  obtain ⟨fetch,grant,seen,out⟩ := Calls.call_replay (base := c.base) t member pc
    image.1.bytes image.2
  have path : Placed.Path .verify c.base t [(Calls.call (site (.cell v))).accesses t]
      ((Calls.call (site (.cell v))).step t) := .step fetch grant (.nil _)
  rwa [seen,out] at path

theorem Dispatch.run (d : Dispatch c l v s) : Path c s (launchLog s) (invoked s v) := by
  have path := d.loaded.prefixPath d.entry d.space d.matched d.grants d.pointers
  exact path.append (callPath d _ d.prepared (keep path d.loaded.image))

attribute [local irreducible] beforeCall

theorem Dispatch.paired (d : Dispatch c l v s) (e : Dispatch c l v t)
    (sp : s.reg 2 = t.reg 2) :
    ∃ events, Path c s events (invoked s v) ∧ Path c t events (invoked t v) ∧
      events.length = 44 := by
  have pc := d.loaded.pc.trans e.loaded.pc.symm
  obtain ⟨logs,len⟩ := d.entry.prefixTrace e.entry pc sp d.space d.matched
  have same : launchLog s = launchLog t := by
    rw [launchLog,launchLog,logs,callLog,callLog,d.prepared.pc,e.prepared.pc,pc]
  refine ⟨_,d.run,same.symm ▸ e.run,?_⟩
  rw [launchLog,List.length_append,len]
  rfl

#print axioms Dispatch.run
#print axioms Dispatch.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Blocks
