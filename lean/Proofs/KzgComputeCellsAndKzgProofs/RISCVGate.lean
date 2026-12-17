import Proofs.KzgComputeCellsAndKzgProofs.RISCVReturn
import Proofs.KzgFk20.RISCVEqual

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

open Crypto.Baseline (Address Region BorrowScope CallAccess)
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)
open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Kzg.Fk20.RISCV64 (Session request layoutAt)
open Crypto.Kzg.BatchInverse (Stack)

variable {rom : Region → Prop}
variable {base : Addr} {s u v : CPU} {size : Nat}
    {c : Invocation rom base s size} {st : TrustedSetup} {w : Session} {b : Bool}

open Crypto.RISCV64.SailPort
open Crypto.BlsClearCofactor.RISCV64 (Retirement)

structure Gate (c : Invocation rom base s size) (st : TrustedSetup) (u : CPU) : Prop where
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

def runtime (g : Gate c st u) (env : Environment rom base s size) (tick : Nat) {m : Machine} (board : ScalarBoard m) (initial : StateAgrees m u) :
    g.call.Environment where
  ambient := {
    schedule := nested env.schedule tick g.route
    event := fun i => env.event (tick + i)
    permitted := fun i t => restrict_event g.route (env.permitted (tick + i) t)
    ram := fun p hit => env.ram p (g.route.protects p hit)
  }
  machine := m
  board := board
  initial := initial

structure Run (g : Gate c st u) (env : Environment rom base s size) (tick : Nat) {m : Machine} (board : ScalarBoard m) (initial : StateAgrees m u) (es : Trace) (last : Machine) (out : CPU) : Prop where
  path : Crypto.Kzg.Fk20.RISCV64.Execution g.call (g.runtime env tick board initial) es out
  result : Session.Outcome (retained c) (g.lib.world g.entry.fit) st u out
  bound : es.length ≤ Session.instructionBound
  allowed : Allowed rom base s size es
  retirement : Retirement (g.runtime env tick board initial).ambient.schedule 0 m u es last out
  state : StateAgrees last out
  system : SystemRegistersAgree m last

theorem operate (g : Gate c st u) (env : Environment rom base s size) (tick : Nat) {m : Machine} (board : ScalarBoard m) (initial : StateAgrees m u)
    {es : Trace} {out : CPU}
    (path : Crypto.Kzg.Fk20.RISCV64.Execution g.call (g.runtime env tick board initial) es out)
    (result : Crypto.Kzg.Fk20.RISCV64.ScheduledResult g.call out) (bound : es.length ≤ Session.instructionBound)
    (allowed : Session.Allowed g.call.rom g.call.world es) :
    ∃ last, Run g env tick board initial es last out := by
  have kept := path
  obtain ⟨_,_,_,_,last,_,_,_,retired,state,system⟩ := kept
  exact ⟨last,path,result,bound,fun e he a ha => g.route.widen (allowed e he a ha),retired,state,system⟩

theorem run (g : Gate c st u) (env : Environment rom base s size) (tick : Nat) {m : Machine} (board : ScalarBoard m) (initial : StateAgrees m u) :
    ∃ out es last, Run g env tick board initial es last out := by
  obtain ⟨out,_,es,path,_,bound,result,_,allowed⟩ :=
    Crypto.Kzg.Fk20.RISCV64.scheduled_pair g.call g.call (g.runtime env tick board initial) (g.runtime env tick board initial)
      ⟨rfl,rfl,rfl⟩
  exact ⟨out,es,g.operate env tick board initial path result bound allowed⟩

theorem pair {t : CPU} {st' : TrustedSetup} {d : Invocation rom base t size}
    (g : Gate c st u) (j : Gate d st' v) (env : Environment rom base s size) (other : Environment rom base t size)
    (tick : Nat) {m : Machine} (board : ScalarBoard m) (initial : StateAgrees m u) {n : Machine} (board₂ : ScalarBoard n) (initial₂ : StateAgrees n v)
    (same : Crypto.Kzg.Fk20.RISCV64.SameCaller g.call j.call) :
    ∃ es x y l r, Run g env tick board initial es l x ∧
      Run j other tick board₂ initial₂ es r y := by
  obtain ⟨x,y,es,p,q,bound,left,right,allowed⟩ :=
    Crypto.Kzg.Fk20.RISCV64.scheduled_pair g.call j.call (g.runtime env tick board initial)
      (j.runtime other tick board₂ initial₂) same
  have a := g.operate env tick board initial p left bound allowed
  have also : Session.Allowed j.call.rom j.call.world es := by
    rw [← same.1,← same.2.1]
    exact allowed
  have z := j.operate other tick board₂ initial₂ q right bound also
  obtain ⟨l,leftRun⟩ := a
  obtain ⟨r,rightRun⟩ := z
  exact ⟨es,x,y,l,r,leftRun,rightRun⟩

#print axioms pair
end Gate

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
