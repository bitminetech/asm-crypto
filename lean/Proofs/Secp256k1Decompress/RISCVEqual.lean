import Proofs.Secp256k1Decompress.RISCVSail
import Proofs.Secp256k1Decompress.RISCVScheduled

namespace Crypto.Secp256k1.Decompress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.Linked (Replay Scheduled)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions OwnedTiming PlacedSailTransfer within_scope frameSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

set_option maxRecDepth 19500
set_option maxHeartbeats 240000

def symbolic : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => borrowScope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Outcome
  stepBound _ := stepBound
  scheduled := fun {base} c env events out => Scheduled (imagesAt base) env.schedule 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    Scheduled (imagesAt base) env.schedule 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => SamePublic a.cpu b.cpu

theorem complete : symbolic.Complete := by
  intro base c env
  obtain ⟨u,events,path,result,bound⟩ := c.invocation.full
  obtain ⟨actual,native,agree,rights⟩ := schedule c env path
  exact ⟨actual,events,native,bound,scheduled_outcome c path result.before result.after agree,rights⟩

theorem timed_pair : OwnedTiming symbolic := by
  intro base a b envA envB same profile
  obtain ⟨_,_,events,pathA,pathB⟩ := paired a.invocation b.invocation same
  obtain ⟨actualA,runA,_,rightsA⟩ := schedule a envA pathA
  obtain ⟨actualB,runB,_,rightsB⟩ := schedule b envB pathB
  exact ⟨actualA,actualB,events,(events.map profile).sum,⟨runA,rfl⟩,⟨runB,rfl⟩,rightsA,rightsB⟩

structure SailEnvironment {base : Addr} (c : Call base) where
  legacy : c.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : ∀ r, ChunkCodePlacement ((imagesAt base).bytes r) ((imagesAt base).address r) c.cpu.mem
  ram : ∀ p, (borrowScope base c.cpu).protected p → RAMWindow p 1

def sailTransfer : PlacedSailTransfer symbolic where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {c} env events out machine =>
    SailRun env.legacy.schedule 0 env.machine c.cpu events machine out ∧
      StateAgrees machine out ∧ SystemRegistersAgree env.machine machine
  realize := by
    intro base c env events out native rights
    have granted (e : List Access) (seen : e ∈ events) (a : Access) (present : a ∈ e) :
        CallAccess (borrowScope base c.cpu) (memoryEvent a) :=
      rights e seen _ (List.mem_map.mpr ⟨a, present, rfl⟩)
    exact scheduled_transfer_preserves_system native c.invocation.code env.placement (code_held c) env.ram granted env.board env.initial

namespace secp256k1_decompress

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete timed_pair (fun _ _ => 1) (fun timed => timed.1)

#print axioms equal

end secp256k1_decompress

end Crypto.Secp256k1.Decompress.RISCV64
