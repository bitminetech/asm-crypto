import Proofs.KzgTrustedSetupOfBytes.RISCVTurn

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout v} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : CPU}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Crypto.Baseline (BorrowScope)
open Crypto.BlsClearCofactor.RISCV64 (Included)
variable {sc : BorrowScope}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)


def Begins (l : Layout v) (base : Addr) (a b : CPU) (c : Series) (u : CPU × CPU) :=
  Enter l base a u.1 c ∧ Enter l base b u.2 c

def Running (l : Layout v) (base : Addr) (a b : CPU) (c : Series) (n : Nat) (u : CPU × CPU) :=
  Loop l base a u.1 c n ∧ Loop l base b u.2 c n

def Stopped (l : Layout v) (base : Addr) (a b : CPU) (route : Route) (u : CPU × CPU) :=
  Ready l base route a u.1 ∧ Ready l base route b u.2

def arrayBound : Nat := 3*5 + 8257*(stepBound)

theorem Setup.prepare (p : Setup l base sc a) (q : Setup l base sc b) (_pub : Same a b) (c : Series) (u : CPU × CPU)
    (r : Begins l base a b c u) :
    (paired base sc).Reach u 5 (Running l base a b c 0) := by
  obtain ⟨d,len,x,y⟩ := Enter.pair p.entry q.entry p.headers q.headers r.1 r.2
  exact ⟨d,(Wrapper.setup c u.1,Wrapper.setup c u.2),len,⟨.wrapper x,.wrapper y⟩,
    r.1.setup p.entry,r.2.setup q.entry⟩

theorem Setup.step (p : Setup l base sc a) (q : Setup l base sc b) (pub : Same a b) (sz : Sized v)
    (c : Series) (i : Fin c.count) (u : CPU × CPU) (r : Running l base a b c i.val u) :
    (paired base sc).Reach u (stepBound) (fun t =>
      Stopped l base a b .invalid t ∨ Running l base a b c (i.val+1) t) := by
  obtain ⟨e,x,y,n,rx,ry,last⟩ := Loop.step_pair (i := i) p q pub sz r.1 r.2
  exact ⟨e,(x,y),n,⟨rx,ry⟩,last⟩

theorem Setup.arrays (p : Setup l base sc a) (q : Setup l base sc b) (pub : Same a b) (sz : Sized v) :
    (paired base sc).Reach (screen v a,screen v b) (arrayBound) (fun t =>
      Stopped l base a b .invalid t ∨ Stopped l base a b .accepted t) := by
  exact Walk.arrays (paired base sc) 5 (stepBound)
    (Begins l base a b) (Running l base a b) (Stopped l base a b .invalid) (Stopped l base a b .accepted)
    (p.prepare q pub) (p.step q pub sz)
    (fun _ h => ⟨h.1.monomial,h.2.monomial⟩)
    (fun _ h => ⟨h.1.second,h.2.second⟩)
    (fun _ h => ⟨h.1.finish sz,h.2.finish sz⟩)
    (screen v a,screen v b) ⟨p.entry.initial sz,q.entry.initial sz⟩

#print axioms Setup.prepare
#print axioms Setup.step
#print axioms Setup.arrays

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages
