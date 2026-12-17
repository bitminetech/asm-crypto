import Proofs.KzgComputeCellsAndKzgProofs.X86Return
import Proofs.KzgFk20.X86Equal

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

open Crypto.Baseline (Address Region BorrowScope CallAccess)
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)
open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Kzg (TrustedSetup)
open X86 (Cpu Val canonical)
open Crypto.Kzg.Fk20.X86_64 (Session request layoutAt)
open Crypto.Kzg.BatchInverse (Stack)

variable {rom : Region → Prop}
variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation rom profile base s size} {st : TrustedSetup} {w : Session} {b : Bool}


structure Gate (c : Invocation rom profile base s size) (st : TrustedSetup) (u : Cpu) : Prop where
  lib : Library c st
  entry : AtCall c u
  args : Fk20Args base s u size
  intact : Intact c u
  coeff : Crypto.Kzg.Fft.Canonical (buffers s size).poly (Crypto.X86_64.byteView u.mem) 4096

namespace Gate

abbrev call (g : Gate c st u) := g.lib.child g.entry g.args g.intact g.coeff

theorem route (g : Gate c st u) :
    Delegated (scope rom profile base s size) (g.call.world.area g.call.rom) :=
  (g.lib.site g.entry.fit).route g.entry.fit

def runtime (g : Gate c st u) (env : Environment c) (tick : Nat) :
    g.call.Environment where
  schedule := nested env tick g.route

structure Run (g : Gate c st u) (env : Environment c) (tick : Nat) (es : Trace) (out : Cpu) : Prop where
  path : Crypto.Kzg.Fk20.X86_64.Execution g.call (g.runtime env tick) es out
  result : Session.Outcome (retained c) (g.lib.world g.entry.fit) st u out
  bound : es.length ≤ Session.instructionBound
  allowed : Allowed rom profile base s size es

theorem operate (g : Gate c st u) (env : Environment c) (tick : Nat)
    {es : Trace} {out : Cpu}
    (path : Crypto.Kzg.Fk20.X86_64.Execution g.call (g.runtime env tick) es out)
    (result : Crypto.Kzg.Fk20.X86_64.ScheduledResult g.call out) (bound : es.length ≤ Session.instructionBound)
    (allowed : Session.Allowed g.call.rom g.call.world es) :
    Run g env tick es out := by
  exact ⟨path,result,bound,fun e he => g.route.widen (allowed e he)⟩

theorem run (g : Gate c st u) (env : Environment c) (tick : Nat) :
    ∃ out es, Run g env tick es out := by
  obtain ⟨out,_,es,path,_,bound,result,_,allowed⟩ :=
    Crypto.Kzg.Fk20.X86_64.scheduled_pair g.call g.call (g.runtime env tick) (g.runtime env tick)
      ⟨rfl,rfl,rfl⟩
  exact ⟨out,es,g.operate env tick path result bound allowed⟩

theorem pair {t : Cpu} {st' : TrustedSetup} {d : Invocation rom profile base t size}
    (g : Gate c st u) (j : Gate d st' v) (env : Environment c) (other : Environment d)
    (tick : Nat)
    (same : Crypto.Kzg.Fk20.X86_64.SameCaller g.call j.call) :
    ∃ es x y, Run g env tick es x ∧
      Run j other tick es y := by
  obtain ⟨x,y,es,p,q,bound,left,right,allowed⟩ :=
    Crypto.Kzg.Fk20.X86_64.scheduled_pair g.call j.call (g.runtime env tick)
      (j.runtime other tick) same
  have a := g.operate env tick p left bound allowed
  have also : Session.Allowed j.call.rom j.call.world es := by
    rw [← same.1,← same.2.1]
    exact allowed
  have z := j.operate other tick q right bound also
  exact ⟨es,x,y,a,z⟩

#print axioms pair
end Gate

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
