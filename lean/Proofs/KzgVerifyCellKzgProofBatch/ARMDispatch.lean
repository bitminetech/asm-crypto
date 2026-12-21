import Proofs.KzgVerifyCellKzgProofBatch.ARMLaunch

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Kzg.BatchImages.IndexCheck.ARM64 (site dispatch target)
open Crypto.Kzg.BatchResult (required)
open Arm64

structure Dispatch (c : Context) (l : Layout) (v : Input) (s : State) : Prop where
  entry : Entry l v s
  loaded : Loaded c s
  space : required v.commitments.size ≤ v.capacity
  matched : Counts.Matches v

def invoked (s : State) (v : Input) := child v s (beforeCall s)

def callLog (s : State) (v : Input) :=
  Calls.callLog (site (.cell v)) s.pc (beforeCall s).sp

def launchLog (s : State) (v : Input) := prefixLog s ++ callLog s v

variable {c : Context} {l : Layout} {v : Input} {s t : State}

theorem Dispatch.prepared (d : Dispatch c l v s) : Prepared l v s (beforeCall s) :=
  d.entry.prepare d.space d.matched

private theorem callPath (d : Dispatch c l v s) (t : State) (p : Prepared l v s t)
    (image : Installed c t) :
    Path c t (Calls.callLog (site (.cell v)) s.pc t.sp) (child v s t) := by
  have pc := p.pc
  rw [d.loaded.pc] at pc
  unfold child
  rw [d.loaded.pc]
  have member : site (.cell v) ∈ Calls.calls .verify := (dispatch (.cell v) c.base).1
  exact Calls.call_replay t member pc image (p.live.trans d.loaded.live)

theorem Dispatch.run (d : Dispatch c l v s) : Path c s (launchLog s v) (invoked s v) := by
  have path := d.loaded.prefixPath d.entry d.space d.matched
  exact path.append (callPath d _ d.prepared (keep path d.loaded.image))

attribute [local irreducible] beforeCall

theorem Dispatch.paired (d : Dispatch c l v s) (e : Dispatch c l v t)
    (sp : s.sp = t.sp) :
    ∃ events, Path c s events (invoked s v) ∧ Path c t events (invoked t v) ∧
      events.length = 42 := by
  have pc := d.loaded.pc.trans e.loaded.pc.symm
  obtain ⟨logs,len⟩ := d.entry.prefixTrace e.entry pc sp d.space d.matched
  have stk : stack s = stack t := by simp only [stack,sp]
  have same : launchLog s v = launchLog t v := by
    rw [launchLog,launchLog,logs,callLog,callLog,d.prepared.sp,e.prepared.sp,pc,stk]
  refine ⟨_,d.run,same.symm ▸ e.run,?_⟩
  rw [launchLog,List.length_append,len]
  rfl

#print axioms Dispatch.run
#print axioms Dispatch.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks
