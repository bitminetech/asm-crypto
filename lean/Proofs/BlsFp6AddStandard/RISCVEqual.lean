import Proofs.BlsFp6AddStandard.RISCVAmbient
import Proofs.BlsFp6AddStandard.RISCVTrace
import Proofs.BlsFp6AddStandard.RISCVClipped
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp6AddStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine StateAgrees readGpr SystemRegistersAgree)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.HMACSHA256 (BorrowedNative)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Output where
  native : CPU
  sail : Machine

def Executed {base : Addr} (c : Call base) (env : Environment c)
    (events : List (List Access)) (out : Output) : Prop :=
  SailRun env.schedule 0 c.machine c.cpu events out.sail out.native ∧
    StateAgrees out.sail out.native ∧ SystemRegistersAgree c.machine out.sail ∧
    ∃ serial, Path c.cpu c.cpu events serial ∧
      ∀ p, ¬ (scope c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

structure VerifiedResult {base : Addr} (c : Call base) (out : Output) : Prop where
  native : Result c out.native
  system : SystemRegistersAgree c.machine out.sail
  saved : ∀ r ∈ saved, readGpr out.sail r = readGpr c.machine r

def specification : BorrowedNative where
  State := Output
  Event := List Access
  Call := Call
  Environment := Environment
  Profile := fun _ => List Access → Nat
  scope c := scope c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env tick s := env.event tick s.native
  permittedEnvironment env tick s := env.permitted tick s.native
  result := VerifiedResult
  stepBound := fun _ => stepCount
  scheduled := Executed
  costed := fun c env profile events out cost => Executed c env events out ∧ cost = (events.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

theorem actual_execution {base : Addr} (c : Call base) (env : Environment c) :
    ∃ out, Executed c env (trace c.cpu) out ∧ VerifiedResult c out ∧
      ∀ e ∈ trace c.cpu, ∀ a ∈ e, CallAccess (scope c.cpu) (memoryEvent a) := by
  let original := c.toResources
  let limited := clipped original
  have agree : SamePublic limited.cpu c.cpu := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have full := run original
  have clippedRun := run limited
  have traces := paired limited original clippedRun full agree
  have allowed := clippedRun.linked.borrowed_accesses (clipped_permissions original)
  rw [traces] at allowed
  obtain ⟨out, scheduled, related⟩ := full.linked.scheduled env.schedule 0 c.placed
    (codeHeld original) (BorrowAgreement.refl _ _) allowed
  obtain ⟨machine, path, model, system⟩ := scheduled.to_sail (outer_placement c) allowed c.board c.agreement
  have result := verified_result c full related
  refine ⟨⟨out, machine⟩, ⟨path, model, system, _, full.linked, full.frame original⟩, ⟨result, system, ?_⟩, allowed⟩
  intro r keep
  exact (model.regs.gprs r).trans ((congrArg some (result.registers r keep)).trans (c.agreement.regs.gprs r).symm)

namespace bls_fp6_add

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base call env
    obtain ⟨out, path, result, owned⟩ := actual_execution call env
    exact ⟨out, trace call.cpu, path, Nat.le_of_eq (trace_size _), result, fun e he a ha => by
      obtain ⟨op, member, rfl⟩ := List.mem_map.mp ha
      exact owned e he op member⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, actualA, _, _⟩ := actual_execution a envA
    obtain ⟨outB, actualB, _, _⟩ := actual_execution b envB
    have eq := paired a.toResources b.toResources (run a.toResources) (run b.toResources) same
    rw [← eq] at actualB
    exact ⟨outA, outB, trace a.cpu, _, ⟨actualA, rfl⟩, ⟨actualB, rfl⟩⟩

#print axioms equal

end bls_fp6_add
end Crypto.BlsFp6AddStandard.RISCV64
