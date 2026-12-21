import Proofs.KzgRecoverCellsAndKzgProofs.ARMIndexReturn

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Kzg.BatchImages.IndexCheck.ARM64 (site dispatch target)
open Crypto.Kzg.BatchResult (required)
open Arm64

structure Launch (c : Context) (l : Layout) (v : Input) (s : State) : Prop extends Dispatch c l v s where
  pointers : Allowed c .pointers (screened s)

def invoked (s : State) (v : Input) := child v s (beforeCall s)

def callLog (s : State) (v : Input) :=
  Calls.callLog (site (.recover v)) s.pc (beforeCall s).sp

def pointerLog (s : State) := Crypto.HMACSHA256.ARM64.decodedEvents (code .pointers) (screened s)
def prefixLog (s : State) := screenLog s ++ pointerLog s
def launchLog (s : State) (v : Input) := prefixLog s ++ callLog s v

variable {c : Context} {l : Layout} {v : Input} {s t : State}

theorem Launch.prepared (d : Launch c l v s) : Prepared l v s (beforeCall s) :=
  d.toDispatch.prepare

private theorem callPath (d : Launch c l v s) (t : State) (p : Prepared l v s t)
    (image : Installed c t) :
    Path c t (Calls.callLog (site (.recover v)) s.pc t.sp) (child v s t) := by
  have pc := p.pc
  rw [d.loaded.pc] at pc
  unfold child
  rw [d.loaded.pc]
  have member : site (.recover v) ∈ Calls.calls .recover := (dispatch (.recover v) c.base).1
  exact Calls.call_replay t member pc image p.live

theorem Launch.run (d : Launch c l v s) : Path c s (launchLog s v) (invoked s v) := by
  obtain ⟨initial,pos⟩ := d.screen
  rw [d.proceed] at pos
  have path := initial.append (step .pointers pos (keep initial d.loaded.image) d.pointers)
  exact path.append (callPath d _ d.prepared (keep path d.loaded.image))

#print axioms Launch.run
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
