import Proofs.BlsHashToG2Point.ARMImages
import Proofs.BlsXmd.ARMSchedule

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation CPUProjection SameCellsOn observedAccessEvent BorrowEnvironment)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsXmd.ARM64 (Context)

local notation "CPU" => Arm64.State
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule HardwareFPCRFrames modelStep modelEnvironment lift_schedule)
open Crypto.HMACSHA256.ARM64 (acceleratedKeySHAEnvironment)
open Crypto.BlsXmd.ARM64 (Schedule)
variable {l : Layout} {base top : Address} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {s t u v a : CPU}
  {e f : List InstructionObservation} {sc : BorrowScope}

structure Includes (sc small : BorrowScope) : Prop where
  held : ∀ p, small.protected p → sc.protected p
  owned : ∀ p, small.exclusive p → sc.exclusive p

theorem Includes.access {other : BorrowScope} (inc : Includes sc other) {e : AccessEvent}
    (h : CallAccess other e) : CallAccess sc e :=
  ⟨fun p r => inc.held p (h.1 p r),fun p w => inc.owned p (h.2.1 p w),h.2.2⟩

abbrev Allowed (sc : BorrowScope) (e : List InstructionObservation) :=
  ∀ i ∈ e, CallAccess sc (observedAccessEvent i)

def Realized (base : Address) (c : Context) {sc : BorrowScope}
    (env : BorrowEnvironment sc (fun _ => True)) (s : CPU)
    (e : List InstructionObservation) (t : CPU) : Prop :=
  ∀ (fpcr : BitVec 32) (tick : Nat) (start : CPU),
    CPUProjection s = CPUProjection start → SameCellsOn sc.protected s.mem start.mem →
    ∃ final, Schedule (image base c) env c.image.fast c.sha modelStep (modelEnvironment env)
        tick ⟨start,fpcr⟩ e ⟨final,fpcr⟩ ∧
      CPUProjection t = CPUProjection final ∧ SameCellsOn sc.protected t.mem final.mem ∧
      Allowed sc e

variable {env : BorrowEnvironment sc (fun _ => True)}

theorem Realized.append (left : Realized base c env s e t) (right : Realized base c env t f u) :
    Realized base c env s (e ++ f) u := by
  intro fp tick actual cpu cells
  obtain ⟨mid,r1,c1,m1,a1⟩ := left fp tick actual cpu cells
  obtain ⟨final,r2,c2,m2,a2⟩ := right fp (tick+e.length) mid c1 m1
  refine ⟨final,.append r1 r2,c2,m2,?_⟩
  intro op hit
  exact (List.mem_append.mp hit).elim (a1 op) (a2 op)

theorem Realized.native (run : LinkedExecution (image base c) s e t) (access : Allowed sc e) :
    Realized base c env s e t := by
  intro fp tick start cpu cells
  obtain ⟨final,actual,regs,mem⟩ := run.scheduled_owned env access tick start cpu cells
  exact ⟨final,.scalar (lift_schedule actual fp),regs,mem,access⟩

theorem realize_hash (inc : Includes sc c.sc) (run : c.Path s e t) :
    Realized base c env s e t := by
  induction run with
  | localRun run access _ =>
    exact .native (place .worker (fun _ => rfl) run) (fun op hit => inc.access (access op hit))
  | accelerated speed ready ran =>
    intro fp tick start cpu cells
    obtain ⟨_,held,owned⟩ := BlsXmd.ARM64.Accelerated.establish ready
    obtain ⟨final,actual,regs,mem,access⟩ :=
      BlsXmd.ARM64.Accelerated.schedule ran env (fun p h => inc.held p (held p h))
        (fun p h => inc.owned p (owned p h)) tick start cpu cells
    refine ⟨final,.sha2 speed ?_,regs,mem,?_⟩
    · simp only [Crypto.ARM64.SHA.runScheduledFramed,actual,Option.map_some]
    · intro ev hit
      obtain ⟨op,mem,rfl⟩ := List.mem_map.mp hit
      exact access op mem
  | append _ _ left right => exact left.append right

theorem Serial.realize (h : Serial base g msg dst a e s) (p : Initial base g msg dst a)
    (perm : ScopedPermissions sc a.mem) (inc : Includes sc c.sc) :
    Realized base c env a e s := by
  cases h with
  | finish body ret =>
    cases body with
    | run pre _ expanded suf _ =>
      have first := pre.linked c
      have last := (suf.linked c).append (ret.linked c)
      have hash := expansion_frame expanded p.hashFrame
      have granted := (perm.transport first.keeps_permissions).transport
        (fun addr => congrFun hash.access.perms addr)
      rw [List.append_assoc]
      exact ((Realized.native first (first.borrowed_accesses perm)).append
        (realize_hash inc expanded.path)).append (.native last (last.borrowed_accesses granted))

#print axioms Includes.access
#print axioms Realized.append
#print axioms Realized.native
#print axioms realize_hash
#print axioms Serial.realize

end Crypto.BlsHashToG2Point.ARM64.Stages
