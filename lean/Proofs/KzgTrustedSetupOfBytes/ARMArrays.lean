import Proofs.KzgTrustedSetupOfBytes.ARMTurn

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout v} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : State}

variable {fast : Bool}
variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)


def Begins (l : Layout v) (base : Address) (fast : Bool) (a b : State) (c : Series) (u : State × State) :=
  Enter l base fast a u.1 c ∧ Enter l base fast b u.2 c

def Running (l : Layout v) (base : Address) (fast : Bool) (a b : State) (c : Series) (n : Nat) (u : State × State) :=
  Loop l base fast a u.1 c n ∧ Loop l base fast b u.2 c n

def Stopped (l : Layout v) (base : Address) (fast : Bool) (a b : State) (route : Route) (u : State × State) :=
  Ready l base fast route a u.1 ∧ Ready l base fast route b u.2

def arrayBound : Nat := 3*5 + 8257*(stepBound)

theorem Setup.prepare (p : Setup l base fast a) (q : Setup l base fast b) (pub : Same a b) (c : Series) (u : State × State)
    (r : Begins l base fast a b c u) :
    (paired base).Reach u 5 (Running l base fast a b c 0) := by
  obtain ⟨d,len,x,y⟩ := Enter.pair p.entry q.entry p.headers q.headers pub.sp r.1 r.2
  exact ⟨d,(Wrapper.setup c u.1,Wrapper.setup c u.2),len,⟨.wrapper x,.wrapper y⟩,
    r.1.setup p.entry,r.2.setup q.entry⟩

theorem Setup.step (p : Setup l base fast a) (q : Setup l base fast b) (pub : Same a b) (sz : Sized v)
    (c : Series) (i : Fin c.count) (u : State × State) (r : Running l base fast a b c i.val u) :
    (paired base).Reach u (stepBound) (fun t =>
      Stopped l base fast a b .invalid t ∨ Running l base fast a b c (i.val+1) t) := by
  obtain ⟨e,x,y,n,rx,ry,last⟩ := Loop.step_pair (i := i) p q pub sz r.1 r.2
  exact ⟨e,(x,y),n,⟨rx,ry⟩,last⟩

theorem Setup.arrays (p : Setup l base fast a) (q : Setup l base fast b) (pub : Same a b) (sz : Sized v) :
    (paired base).Reach (screen v a,screen v b) (arrayBound) (fun t =>
      Stopped l base fast a b .invalid t ∨ Stopped l base fast a b .accepted t) := by
  exact Walk.arrays (paired base) 5 (stepBound)
    (Begins l base fast a b) (Running l base fast a b) (Stopped l base fast a b .invalid) (Stopped l base fast a b .accepted)
    (p.prepare q pub) (p.step q pub sz)
    (fun _ h => ⟨h.1.monomial,h.2.monomial⟩)
    (fun _ h => ⟨h.1.second,h.2.second⟩)
    (fun _ h => ⟨h.1.finish sz,h.2.finish sz⟩)
    (screen v a,screen v b) ⟨p.entry.initial sz,q.entry.initial sz⟩

#print axioms Setup.prepare
#print axioms Setup.step
#print axioms Setup.arrays

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages
