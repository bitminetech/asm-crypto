import Proofs.KzgRecoverCellsAndKzgProofs.X86IndexReturn

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks

open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.Kzg.BatchImages.IndexCheck.X86_64 (site dispatch target)
open Crypto.Kzg.BatchResult (required)
open X86
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

structure Launch (c : Context) (l : Layout) (v : Input) (s : Cpu) : Prop extends Dispatch c l v s where
  pointers : Allowed c .pointers (screened s)
  canonicalTarget : canonical (BatchImages.IndexCheck.X86_64.target (.recover v) c.base) = true
  push : PermittedAccesses c.auth (beforeCall s) (Calls.call (site (.recover v)))
    (Calls.callPush (beforeCall s))

def invoked (s : Cpu) (v : Input) := child v s (beforeCall s)

def callLog (s : Cpu) (v : Input) :=
  [((beforeCall s).rip,Calls.call (site (.recover v)),Calls.callPush (beforeCall s))]

def pointerLog (s : Cpu) := Crypto.HMACSHA256.X86_64.rangeEvents (code .pointers) (screened s)
def prefixLog (s : Cpu) := screenLog s ++ pointerLog s
def launchLog (s : Cpu) (v : Input) := prefixLog s ++ callLog s v

variable {c : Context} {l : Layout} {v : Input} {s t : Cpu}

theorem Launch.prepared (d : Launch c l v s) : Prepared l v s (beforeCall s) :=
  d.toDispatch.prepare

private theorem callPath (d : Launch c l v s) (t : Cpu) (p : Prepared l v s t)
    (image : Installed c t)
    (push : PermittedAccesses c.auth t (Calls.call (site (.recover v))) (Calls.callPush t)) :
    Path c t [(t.rip,Calls.call (site (.recover v)),Calls.callPush t)] (child v s t) := by
  have pc := p.pc
  rw [d.loaded.pc] at pc
  unfold child
  rw [d.loaded.pc]
  have member : site (.recover v) ∈ Calls.calls c.adx .recover := (dispatch c.adx (.recover v) c.base).1
  have dest := (dispatch c.adx (.recover v) c.base).2.1
  exact Placed.call_replay t member pc image p.live (by rw [dest]; exact d.canonicalTarget) push

theorem Launch.run (d : Launch c l v s) : Path c s (launchLog s v) (invoked s v) := by
  obtain ⟨initial,pos⟩ := d.screen
  rw [d.proceed] at pos
  have path := initial.append (step .pointers pos (keep initial d.loaded.image) d.pointers)
  exact path.append (callPath d _ d.prepared (keep path d.loaded.image) d.push)

#print axioms Launch.run
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
