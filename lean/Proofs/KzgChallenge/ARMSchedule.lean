import Proofs.KzgChallenge.ARMTrace
import Proofs.KzgFrPow.ARMFPCR

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsFp12Mul.ARM64 (view restore_linked_path)
open Crypto.HMACSHA256 (regionSlice_inside)

variable {image : Image} {base : Word} {c : Invocation image base}

-- The scalar path is a single linked schedule. For SHA2 the observed
-- SIMD instruction carries its own access decoder and framed scheduler.
def Started (image : Image) (base : Word) {sc : BorrowScope}
    (env : BorrowEnvironment sc (fun _ => True)) (fpcr : BitVec 32) (s : State)
    (head sha : List InstructionObservation) (out : State) : Prop :=
  if image.fast then
    ∃ entry events, FramedSchedule (text image base) env modelStep (modelEnvironment env)
      0 ⟨s, fpcr⟩ head ⟨entry, fpcr⟩ ∧
    Crypto.ARM64.SHA.runScheduledFramed (address image base .hash)
      (Crypto.HMACSHA256.ARM64.acceleratedKeySHAEnvironment env) sha.length head.length
      ⟨entry, fpcr⟩ = some (⟨out, fpcr⟩, events) ∧
    sha = events.map Crypto.ARM64.SHA.Event.observation
  else FramedSchedule (text image base) env modelStep (modelEnvironment env)
      0 ⟨s, fpcr⟩ (head ++ sha) ⟨out, fpcr⟩

def FullSchedule (image : Image) (base : Word) {sc : BorrowScope}
    (env : BorrowEnvironment sc (fun _ => True)) (fpcr : BitVec 32) (s : State)
    (events : List InstructionObservation) (out : Crypto.ARM64.CallFrame.State) : Prop :=
  ∃ head sha tail middle, events = (head ++ sha) ++ tail ∧
    Started image base env fpcr s head sha middle ∧
    FramedSchedule (text image base) env modelStep (modelEnvironment env)
      (head.length + sha.length) ⟨middle, fpcr⟩ tail out

theorem schedule_head {copied hashed : State} {head sha : List InstructionObservation}
    (init : LinkedExecution (text image base) c.cpu head (hashEntry image base copied))
    (run : HashRun c copied head hashed sha) (env : c.Environment) (fpcr : BitVec 32) :
    let sc := scope image base c.cpu
    ∃ serial actual, hashed = view sc serial ∧
      (∀ p, ¬sc.exclusive p → serial.mem.cells p = c.original.mem.cells p) ∧
      Started image base env fpcr c.original head sha actual ∧
      CPUProjection serial = CPUProjection actual ∧ SameCellsOn sc.protected serial.mem actual.mem ∧
      ∀ e ∈ head ++ sha, CallAccess sc (observedAccessEvent e) := by
  cases run with
  | scalar slow path result =>
    have joined := init.append path
    have access := joined.borrowed_accesses c.authority
    obtain ⟨serial, lifted, same, frame⟩ := restore_linked_path joined c.original c.projected
    obtain ⟨actual, scheduled, cpu, cells⟩ := lifted.scheduled_owned env access 0 c.original rfl (fun _ _ => rfl)
    refine ⟨serial, actual, same, frame, ?_, cpu, cells, access⟩
    simpa only [Started, slow, Bool.false_eq_true, if_false] using lift_schedule scheduled fpcr
  | @sha entry final trace fast entered untouched projected res ran =>
    have access := init.borrowed_accesses c.authority
    obtain ⟨before, start, regs, mem⟩ := entered.scheduled_owned env access 0 c.original rfl (fun _ _ => rfl)
    obtain ⟨actual, scheduled, cpu, cells, allowed⟩ :=
      Accelerated.schedule ran.hash env ran.held ran.owned head.length before regs mem
    refine ⟨final, actual, rfl, ?_, ?_, cpu, cells, ?_⟩
    · intro p outside
      have stackAway : ¬(Accelerated.nested c.cpu.sp).Contains p := fun hit => outside
        (res.stackBorrow p (regionSlice_inside _ _ _ (Crypto.HMACSHA256.stackRegion_valid _ _ res.available)
          (by change _ ≤ 512; decide) _ hit))
      have digestAway : ¬(hashOutput (scratchData c.cpu)).Contains p := fun hit => outside
        (res.workBorrow p (regionSlice_inside _ _ _ res.workValid (by change _ ≤ 131232; decide) _ hit))
      exact (ran.frame p stackAway digestAway).trans (untouched p outside)
    · simp only [Started, fast, if_true, List.length_map]
      refine ⟨before, trace, lift_schedule start fpcr, ?_, rfl⟩
      simp only [Crypto.ARM64.SHA.runScheduledFramed, scheduled, Option.map_some]
    · intro e hit
      rcases List.mem_append.mp hit with early | hash
      · exact access e early
      · obtain ⟨event, member, rfl⟩ := List.mem_map.mp hash
        exact allowed event member

#print axioms schedule_head

end Crypto.Kzg.Challenge.ARM64
