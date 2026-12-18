import Proofs.BlsXmd.ARMPath
import Proofs.KzgFrPow.ARMFPCR

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 850000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule HardwareFPCRFrames modelStep modelEnvironment lift_schedule)
open Crypto.HMACSHA256.ARM64 (acceleratedKeySHAEnvironment)

local notation "Machine" => Crypto.ARM64.CallFrame.State

inductive Schedule {α : Type} (text : α → Program) {sc : BorrowScope}
    (env : BorrowEnvironment sc (fun _ => True)) (fast : Bool) (base : Address)
    (step : Instr → Machine → Machine → Prop) (advance : Nat → Machine → Machine) :
    Nat → Machine → List InstructionObservation → Machine → Prop where
  | scalar {tick s out events} (run : FramedSchedule text env step advance tick s events out) :
      Schedule text env fast base step advance tick s events out
  | sha2 {tick s out events} (speed : fast = true)
      (run : Crypto.ARM64.SHA.runScheduledFramed base (acceleratedKeySHAEnvironment env)
        (List.length events) tick s = some (out,events)) :
      Schedule text env fast base step advance tick s (events.map Crypto.ARM64.SHA.Event.observation) out
  | append {tick s mid out head tail}
      (left : Schedule text env fast base step advance tick s head mid)
      (right : Schedule text env fast base step advance (tick+head.length) mid tail out) :
      Schedule text env fast base step advance tick s (head ++ tail) out

variable {α : Type} {text : α → Program} {sc : BorrowScope} {base : Address} {fast : Bool}
  {events : List InstructionObservation}

theorem Schedule.preservesFPCR {env : BorrowEnvironment sc (fun _ => True)}
    {tick : Nat} {before after : Machine} {step advance}
    (frames : HardwareFPCRFrames step)
    (ambient : ∀ t s, (advance t s).fpcr = s.fpcr)
    (run : Schedule text env fast base step advance tick before events after) :
    after.fpcr = before.fpcr := by
  induction run with
  | scalar ran => exact ran.preservesFPCR frames ambient
  | append _ _ left right => exact right.trans left
  | sha2 _ ran =>
    unfold Crypto.ARM64.SHA.runScheduledFramed at ran
    obtain ⟨⟨out,trace⟩,_,eq⟩ := Option.map_eq_some_iff.mp ran
    exact (congrArg Crypto.ARM64.CallFrame.State.fpcr (Prod.mk.inj eq).1).symm

theorem Path.scheduled {s out : CPU}
    (path : Path text sc fast base s events out) (env : BorrowEnvironment sc (fun _ => True))
    (fpcr : BitVec 32) (tick : Nat) (start : CPU)
    (cpu : CPUProjection s = CPUProjection start)
    (cells : SameCellsOn sc.protected s.mem start.mem) :
    ∃ final, Schedule text env fast base modelStep (modelEnvironment env)
        tick ⟨start,fpcr⟩ events ⟨final,fpcr⟩ ∧
      CPUProjection out = CPUProjection final ∧ SameCellsOn sc.protected out.mem final.mem ∧
      ∀ e ∈ events, CallAccess sc (observedAccessEvent e) := by
  induction path generalizing tick start with
  | localRun run access _ =>
    obtain ⟨final,actual,regs,mem⟩ := run.scheduled_owned env access tick start cpu cells
    exact ⟨final,.scalar (lift_schedule actual fpcr),regs,mem,access⟩
  | accelerated speed ready ran =>
    obtain ⟨_,held,owned⟩ := Accelerated.establish ready
    obtain ⟨final,actual,regs,mem,access⟩ :=
      Accelerated.schedule ran env held owned tick start cpu cells
    refine ⟨final,.sha2 speed ?_,regs,mem,?_⟩
    · simp only [Crypto.ARM64.SHA.runScheduledFramed,actual,Option.map_some]
    · intro e h
      obtain ⟨ev,mem,rfl⟩ := List.mem_map.mp h
      exact access ev mem
  | @append s mid out head tail _ _ left right =>
    obtain ⟨first,r1,c1,m1,a1⟩ := left tick start cpu cells
    obtain ⟨final,r2,c2,m2,a2⟩ := right (tick+head.length) first c1 m1
    refine ⟨final,.append r1 r2,c2,m2,?_⟩
    intro e h
    exact (List.mem_append.mp h).elim (a1 e) (a2 e)

#print axioms Schedule.preservesFPCR
#print axioms Path.scheduled

end Crypto.BlsXmd.ARM64
