import Proofs.KzgFrPow.RISCVPublic
import Proofs.KzgFrPow.RISCVSchedule
import Proofs.KzgFrPow.RISCVTraceBound
import Proofs.KzgFrPow.RISCVSailLinked

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.BlsFp6Mul.RISCV64 (view_mem restricted_read64)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (OwnedTiming PlacedSailTransfer)

def symbolic : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} call => scope base call.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound _ := serialBound
  scheduled := fun {base} call env events out => LinkedSchedule base env.schedule 0 call.cpu events out
  costed := fun {base} call env profile events out cost =>
    LinkedSchedule base env.schedule 0 call.cpu events out ∧ cost = (events.map profile).sum
  samePublic := PublicCall

theorem complete : symbolic.Complete := by
  intro base c env
  obtain ⟨out, run, result, permitted⟩ := c.schedule env
  exact ⟨out, Events c, run, serial_events_bound c.borrowed.cpu, result, ownership_events c permitted⟩

theorem paired : OwnedTiming symbolic := by
  intro base a b envA envB shared profile
  obtain ⟨left, runA, _, rightsA⟩ := a.schedule envA
  obtain ⟨right, runB, _, rightsB⟩ := b.schedule envB
  have value (c : Invocation base) : exponentAt c.borrowed.cpu = exponentAt c.cpu := by
    simp only [exponentAt, Invocation.borrowed, view_mem, readLimbs, restricted_read64]
    rfl
  have publicState : PublicCall a.borrowed b.borrowed :=
    ⟨shared.stack, shared.source, shared.exponent, shared.destination, shared.link,
      (value a).trans (shared.value.trans (value b).symm)⟩
  have same : Events a = Events b := serial_events_public publicState
  rw [← same] at runB rightsB
  exact ⟨left, right, Events a, ((Events a).map profile).sum, ⟨runA, rfl⟩, ⟨runB, rfl⟩,
    ownership_events a rightsA, ownership_events b rightsB⟩

structure SailEnvironment {base : Addr} (c : Invocation base) where
  legacy : c.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : ∀ r : Routine, ChunkCodePlacement r.bytes (r.address base) c.cpu.mem
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

def sailTransfer : PlacedSailTransfer symbolic where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {c} env events out actual =>
    SailRun env.legacy.schedule 0 env.machine c.cpu events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base c env events out native rights
    have granted (e : List Access) (seen : e ∈ events) (a : Access) (owned : a ∈ e) :
        CallAccess (scope base c.cpu) (memoryEvent a) :=
      rights e seen _ (List.mem_map.mpr ⟨a, owned, rfl⟩)
    exact scheduled_transfer_preserves_system native c.code env.placement (fun p h => by obtain ⟨r,j,fit,rfl⟩ := h; exact c.code_held r j fit) env.ram granted env.board env.initial

namespace kzg_fr_pow

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete paired (fun _ _ => 1) (fun timed => timed.1)

#print axioms equal

end kzg_fr_pow

end Crypto.Kzg.FrPow.RISCV64
