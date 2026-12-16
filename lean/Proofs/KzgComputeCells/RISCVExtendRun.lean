import Proofs.KzgComputeCells.RISCVNested
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.Baseline (CallAccess)
open Crypto.RISCV64 (Access memoryEvent)
open Crypto.RISCV64.SailPort

variable {base : Addr} {s u : CPU} {size : Nat}
    {c : Invocation base s size} (h : AtCall c u) (args : ExtendArgs base s u size)
    (canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.ExtendedCells.RISCV64.coeff u) u.mem 4096)
    (env : Environment base s size) (tick : Nat)

variable {m : Machine} (board : ScalarBoard m) (initial : StateAgrees m u)

def extendEnv : Crypto.Kzg.ExtendedCells.RISCV64.Environment (extendBase base) u where
  schedule := nested env.schedule tick (args.delegate h.parent)
  event i := env.event (tick + i)
  permitted i t := restrict_event (args.delegate h.parent) (env.permitted (tick + i) t)
  machine := m
  board := board
  initial := initial
  parentPlacement := (c.image.extendImage u h.fixed).parentPlacement
  reversalPlacement := (c.image.extendImage u h.fixed).reversalPlacement
  rootsPlacement := (c.image.extendImage u h.fixed).rootsPlacement
  ram p hit := env.ram p ((args.delegate h.parent).protects p hit)
  encoderPlacement := (c.image.extendImage u h.fixed).encoderPlacement

structure ExtendRun (limit : Nat) (events : Trace) (last : Machine) (out : CPU) : Prop where
  path : Crypto.Kzg.ExtendedCells.RISCV64.Checked (extendCallAt h args canonical) (extendEnv h args env tick board initial) limit events last out
  result : Crypto.Kzg.ExtendedCells.RISCV64.Result (extendBase base) u out
  bound : events.length ≤ limit
  allowed : Allowed base s size events
  keeps : ∀ p, (scope base s size).protected p → ¬(Crypto.Kzg.ExtendedCells.RISCV64.scope (extendBase base) u).exclusive p →
    out.mem.cells p = u.mem.cells p
  permissions : ∀ p, (scope base s size).protected p → out.mem.perm p = u.mem.perm p
  state : StateAgrees last out
  system : SystemRegistersAgree m last

theorem extend_run : ∃ out events last,
    ExtendRun h args canonical env tick board initial (Crypto.Kzg.ExtendedCells.RISCV64.stepBound) events last out := by
  let call := (extendCallAt h args canonical)
  let nestedEnv := (extendEnv h args env tick board initial)
  have route := (args.delegate h.parent)
  obtain ⟨_,_,_,checked,ready⟩ := Crypto.Kzg.ExtendedCells.RISCV64.entry call nestedEnv
  obtain ⟨events,last,_,out,_,done,_,result,_,_,_⟩ :=
    Crypto.Kzg.ExtendedCells.RISCV64.complete_pair (a := call) (b := call) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ checked checked ready ready
  have access := done.allowed
  have path := done.path
  have bound := done.bound
  refine ⟨out,events,last,done,result,bound,?_,?_,?_,done.state,done.system⟩
  · exact fun e hit a seen => route.widen (access e hit a seen)
  · intro p hit away
    apply history_keeps path (nested_holds env.schedule tick route hit)
    exact fun e he a ha w => away ((access e he a ha).2.1 p w)
  · exact fun _ hit => history_permissions path (nested_holds env.schedule tick route hit)

#print axioms extend_run

end Crypto.Kzg.ComputeCells.RISCV64
