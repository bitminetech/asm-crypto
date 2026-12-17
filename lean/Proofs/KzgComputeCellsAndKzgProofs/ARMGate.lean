import Proofs.KzgComputeCellsAndKzgProofs.ARMReturn
import Proofs.KzgFk20.ARMEqual
import Proofs.KzgFk20.ARMFPCR
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

open Crypto.Baseline (Address Region BorrowScope CallAccess)
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)
open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Arm64 (State)
open Crypto.Kzg.Fk20.ARM64 (Session request layoutAt)
open Crypto.Kzg.BatchInverse (Stack)

variable {rom : Region → Prop}
variable {base : Word} {s u v : State} {size : Nat}
    {c : Invocation rom base s size} {st : TrustedSetup} {w : Session} {b : Bool}


structure Gate (c : Invocation rom base s size) (st : TrustedSetup) (u : State) : Prop where
  lib : Library c st
  entry : AtCall c u
  args : Fk20Args base s u size
  intact : Intact c u
  coeff : Crypto.Kzg.Fft.Canonical (buffers s size).poly u.mem 4096

namespace Gate

abbrev call (g : Gate c st u) := g.lib.child g.entry g.args g.intact g.coeff

theorem route (g : Gate c st u) :
    Delegated (scope rom base s size) (g.call.world.area g.call.rom) :=
  (g.lib.site g.entry.fit).route g.entry.fit

def runtime (g : Gate c st u) (env : Environment rom base s size) (tick : Nat) (fpcr : BitVec 32) :
    g.call.Environment where
  schedule := nested env tick g.route
  fpcr := fpcr

structure Run (g : Gate c st u) (env : Environment rom base s size) (tick : Nat) (fpcr : BitVec 32) (es : Trace) (out : State) : Prop where
  path : Crypto.Kzg.Fk20.ARM64.Execution g.call (g.runtime env tick fpcr) es out
  result : Session.Outcome (retained c) (g.lib.world g.entry.fit) st u out
  bound : es.length ≤ Session.instructionBound
  allowed : Allowed rom base s size es
  framed : Crypto.Kzg.Fk20.ARM64.FramedExecution g.call (g.runtime env tick fpcr) es out

theorem operate (g : Gate c st u) (env : Environment rom base s size) (tick : Nat) (fpcr : BitVec 32)
    {es : Trace} {out : State}
    (path : Crypto.Kzg.Fk20.ARM64.Execution g.call (g.runtime env tick fpcr) es out)
    (result : Crypto.Kzg.Fk20.ARM64.ScheduledResult g.call out) (bound : es.length ≤ Session.instructionBound)
    (allowed : Session.Allowed g.call.rom g.call.world es) :
    Run g env tick fpcr es out := by
  exact ⟨path,result,bound,fun e he => g.route.widen (allowed e he),Crypto.Kzg.Fk20.ARM64.execution_framed path⟩

theorem run (g : Gate c st u) (env : Environment rom base s size) (tick : Nat) (fpcr : BitVec 32) :
    ∃ out es, Run g env tick fpcr es out := by
  obtain ⟨out,_,es,path,_,bound,result,_,allowed⟩ :=
    Crypto.Kzg.Fk20.ARM64.scheduled_pair g.call g.call (g.runtime env tick fpcr) (g.runtime env tick fpcr)
      ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨out,es,g.operate env tick fpcr path result bound allowed⟩

theorem pair {t : State} {st' : TrustedSetup} {d : Invocation rom base t size}
    (g : Gate c st u) (j : Gate d st' v) (env : Environment rom base s size) (other : Environment rom base t size)
    (tick : Nat) (fpcr : BitVec 32) (fpcr₂ : BitVec 32)
    (same : Crypto.Kzg.Fk20.ARM64.SameCaller g.call j.call) :
    ∃ es x y, Run g env tick fpcr es x ∧
      Run j other tick fpcr₂ es y := by
  obtain ⟨x,y,es,p,q,bound,left,right,allowed⟩ :=
    Crypto.Kzg.Fk20.ARM64.scheduled_pair g.call j.call (g.runtime env tick fpcr)
      (j.runtime other tick fpcr₂) same
  have a := g.operate env tick fpcr p left bound allowed
  have also : Session.Allowed j.call.rom j.call.world es := by
    rw [← same.1,← same.2.1]
    exact allowed
  have z := j.operate other tick fpcr₂ q right bound also
  exact ⟨es,x,y,a,z⟩

#print axioms pair
end Gate

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
