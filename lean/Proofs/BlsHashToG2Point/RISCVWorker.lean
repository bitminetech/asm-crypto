import Proofs.BlsXmd.RISCVSchedule
import Proofs.BlsClearCofactor.RISCVAmbient

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Address BorrowScope CallAccess)
open Crypto.BlsClearCofactor.RISCV64 (Included Permits Trace Ambient)
open Crypto.BlsXmd.RISCV64 (Path Context Events Schedule HashScope Allowed schedule_segment unitTiming)
variable {s u : CPU} {events : Events} {sc : BorrowScope}

theorem schedule_worker {c : Context} (inc : Included c.sc sc)
    (ram : ∀ p, sc.protected p → RAMWindow p 1) (path : Path c s events u) (env : MemorySchedule sc.protected)
    (tick : Nat) (start : CPU) (agree : BorrowAgreement sc.protected s start)
    {m : Machine} (board : ScalarBoard m) (state : StateAgrees m start) :
    ∃ final out, Schedule env tick m start events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree m final ∧ BorrowAgreement sc.protected u out ∧ Allowed sc events := by
  induction path generalizing m tick start with
  | @scalar s out events part ops place run allow frame =>
    obtain ⟨f,v,ran,actual,sys,eq⟩ := schedule_segment run sc (inc.permissions allow) env tick agree
      place.image place.place (fun i fit => inc.protectedAt _ (place.held i fit)) ram (part.valid c.image) (part.certificate c.image) board state
    exact ⟨f,v,.scalar ran,actual,sys,eq,inc.permissions allow⟩
  | hash run scope place =>
    have larger : HashScope sc _ _ _ :=
      ⟨fun p h => inc.protectedAt p (scope.held p h),fun p h => inc.exclusiveAt p (scope.owns p h)⟩
    obtain ⟨f,v,ran,actual,eq,sys⟩ := run.scheduled larger place env unitTiming tick start agree board state
    exact ⟨f,v,.sha run agree ran,actual,sys,eq,run.allowed larger⟩
  | @append s t u head tail _ _ left right =>
    obtain ⟨a,x,first,st,sys,eq,access⟩ := left tick start agree board state
    obtain ⟨b,y,last,st',sys',eq',access'⟩ := right (tick+head.length) x eq (board.of_system sys) st
    refine ⟨b,y,.append first last,st',sys.trans sys',eq',?_⟩
    intro e h
    exact (List.mem_append.mp h).elim (access e) (access' e)

#print axioms schedule_worker

end Crypto.BlsHashToG2Point.RISCV64.Stages
