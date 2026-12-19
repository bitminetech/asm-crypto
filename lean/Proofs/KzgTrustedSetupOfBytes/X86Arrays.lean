import Proofs.KzgTrustedSetupOfBytes.X86Turn

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout v} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Wrapper (target arithmeticFamily)

def Begins (l : Layout v) (base : Val) (a b : Cpu) (c : Series) (u : Cpu × Cpu) :=
  Enter l base a u.1 c ∧ Enter l base b u.2 c

def Running (l : Layout v) (base : Val) (a b : Cpu) (c : Series) (n : Nat) (u : Cpu × Cpu) :=
  Loop l base a u.1 c n ∧ Loop l base b u.2 c n

def Stopped (l : Layout v) (base : Val) (a b : Cpu) (route : Route) (u : Cpu × Cpu) :=
  Ready l base route a u.1 ∧ Ready l base route b u.2

def arrayBound (fast : Bool) : Nat := 3*5 + 8257*(stepBound fast)

theorem Setup.prepare (p : Setup l base fast auth a) (q : Setup l base fast right b) (_pub : Same a b) (c : Series) (u : Cpu × Cpu)
    (r : Begins l base a b c u) :
    (paired base fast auth right).Reach u 5 (Running l base a b c 0) := by
  obtain ⟨d,len,x,y⟩ := Enter.pair p.entry q.entry p.headers q.headers r.1 r.2
  exact ⟨d,(Wrapper.setup c u.1,Wrapper.setup c u.2),len,⟨.wrapper x,.wrapper y⟩,
    r.1.setup p.entry,r.2.setup q.entry⟩

theorem Setup.step (p : Setup l base fast auth a) (q : Setup l base fast right b) (pub : Same a b) (sz : Sized v)
    (c : Series) (i : Fin c.count) (u : Cpu × Cpu) (r : Running l base a b c i.val u) :
    (paired base fast auth right).Reach u (stepBound fast) (fun t =>
      Stopped l base a b .invalid t ∨ Running l base a b c (i.val+1) t) := by
  obtain ⟨e,x,y,n,rx,ry,last⟩ := Loop.step_pair (i := i) p q pub sz r.1 r.2
  exact ⟨e,(x,y),n,⟨rx,ry⟩,last⟩

theorem Setup.arrays (p : Setup l base fast auth a) (q : Setup l base fast right b) (pub : Same a b) (sz : Sized v) :
    (paired base fast auth right).Reach (screen v a,screen v b) (arrayBound fast) (fun t =>
      Stopped l base a b .invalid t ∨ Stopped l base a b .accepted t) := by
  exact Walk.arrays (paired base fast auth right) 5 (stepBound fast)
    (Begins l base a b) (Running l base a b) (Stopped l base a b .invalid) (Stopped l base a b .accepted)
    (p.prepare q pub) (p.step q pub sz)
    (fun _ h => ⟨h.1.monomial,h.2.monomial⟩)
    (fun _ h => ⟨h.1.second,h.2.second⟩)
    (fun _ h => ⟨h.1.finish sz,h.2.finish sz⟩)
    (screen v a,screen v b) ⟨p.entry.initial sz,q.entry.initial sz⟩

#print axioms Setup.prepare
#print axioms Setup.step
#print axioms Setup.arrays

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages
