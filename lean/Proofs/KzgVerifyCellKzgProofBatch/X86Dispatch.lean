import Proofs.KzgVerifyCellKzgProofBatch.X86Launch

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks

open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.Kzg.BatchImages.IndexCheck.X86_64 (site dispatch target)
open Crypto.Kzg.BatchResult (required)
open X86
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

structure Dispatch (c : Context) (l : Layout) (v : Input) (s : Cpu) : Prop where
  entry : Entry l v s
  loaded : Loaded c s
  space : required v.commitments.size ≤ v.capacity
  matched : Counts.Matches v
  grants : Grants c s
  pointers : Allowed c .pointers (compared s).1
  canonicalTarget : canonical (target (.cell v) c.base) = true
  push : PermittedAccesses c.auth (beforeCall s) (Calls.call (site (.cell v)))
    (Calls.callPush (beforeCall s))

def invoked (s : Cpu) (v : Input) := child v s (beforeCall s)

def callLog (s : Cpu) (v : Input) :=
  [((beforeCall s).rip,Calls.call (site (.cell v)),Calls.callPush (beforeCall s))]

def launchLog (s : Cpu) (v : Input) := prefixLog s ++ callLog s v

variable {c : Context} {l : Layout} {v : Input} {s t : Cpu}

private theorem can (d : Dispatch c l v s) : canonical (s.rip + 2352#64) = true := by
  rw [d.loaded.pc]
  exact c.mismatch

theorem Dispatch.prepared (d : Dispatch c l v s) : Prepared l v s (beforeCall s) :=
  d.entry.prepare d.space d.matched (can d)

private theorem callPath (d : Dispatch c l v s) (t : Cpu) (p : Prepared l v s t)
    (image : Installed c t)
    (push : PermittedAccesses c.auth t (Calls.call (site (.cell v))) (Calls.callPush t)) :
    Path c t [(t.rip,Calls.call (site (.cell v)),Calls.callPush t)] (child v s t) := by
  have pc := p.pc
  rw [d.loaded.pc] at pc
  unfold child
  rw [d.loaded.pc]
  have member : site (.cell v) ∈ Calls.calls c.adx .verify := (dispatch c.adx (.cell v) c.base).1
  have dest := (dispatch c.adx (.cell v) c.base).2.1
  exact Placed.call_replay t member pc image p.live (by rw [dest]; exact d.canonicalTarget) push

theorem Dispatch.run (d : Dispatch c l v s) : Path c s (launchLog s v) (invoked s v) := by
  have path := d.loaded.prefixPath d.entry d.space d.matched d.grants d.pointers
  exact path.append (callPath d _ d.prepared (keep path d.loaded.image) d.push)

attribute [local irreducible] beforeCall

theorem Dispatch.paired (d : Dispatch c l v s) (e : Dispatch c l v t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ events, Path c s events (invoked s v) ∧ Path c t events (invoked t v) ∧
      events.length = 38 := by
  have pc := d.loaded.pc.trans e.loaded.pc.symm
  obtain ⟨logs,len⟩ := d.entry.prefixTrace e.entry pc sp d.space d.matched (can d)
  have stk : stack s = stack t := by simp only [stack,sp]
  have same : launchLog s v = launchLog t v := by
    rw [launchLog,launchLog,logs,callLog,callLog,Calls.callPush,Calls.callPush,d.prepared.pc,e.prepared.pc,d.prepared.sp,e.prepared.sp,pc,stk]
  refine ⟨_,d.run,same.symm ▸ e.run,?_⟩
  rw [launchLog,List.length_append,len]
  rfl

#print axioms Dispatch.run
#print axioms Dispatch.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks
