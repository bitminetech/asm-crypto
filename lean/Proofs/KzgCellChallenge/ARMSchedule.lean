import Proofs.KzgCellChallenge.ARMHashPath
import Proofs.KzgFrPow.ARMFPCR

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

namespace Crypto.Kzg.CellChallenge.ARM64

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
    (env : BorrowEnvironment sc (fun _ => True)) (tick : Nat) (fpcr : BitVec 32) (s : State)
    (head sha : List InstructionObservation) (out : State) : Prop :=
  if image.fast then
    ∃ entry events, FramedSchedule (text image base) env modelStep (modelEnvironment env)
      tick ⟨s, fpcr⟩ head ⟨entry, fpcr⟩ ∧
    Crypto.ARM64.SHA.runScheduledFramed (shaBase image base)
      (Crypto.HMACSHA256.ARM64.acceleratedKeySHAEnvironment env) sha.length (tick + head.length)
      ⟨entry, fpcr⟩ = some (⟨out, fpcr⟩, events) ∧
    sha = events.map Crypto.ARM64.SHA.Event.observation
  else FramedSchedule (text image base) env modelStep (modelEnvironment env)
      tick ⟨s, fpcr⟩ (head ++ sha) ⟨out, fpcr⟩

theorem schedule_head (c : Invocation image base)
    (origin : State) (start : State) (registers : CPUProjection origin = CPUProjection start)
    (agree : SameCellsOn c.scope.protected origin.mem start.mem)
    (seen : framed c.cpu = view c.scope origin)
    (loadedSha : (text image base .sha).CodeLoaded origin.mem)
    (env : BorrowEnvironment c.scope (fun _ => True)) (fpcr : BitVec 32) (tick : Nat) :
    ∃ transcript hashed head sha serial actual, HashPath c transcript hashed head sha ∧
      hashed = view c.scope serial ∧
      (∀ p, ¬c.scope.exclusive p → serial.mem.cells p = origin.mem.cells p) ∧
      Started image base env tick fpcr start head sha actual ∧
      CPUProjection serial = CPUProjection actual ∧
      SameCellsOn c.scope.protected serial.mem actual.mem ∧
      ∀ e ∈ head ++ sha, CallAccess c.scope (observedAccessEvent e) := by
  obtain ⟨before, head, path, ready, loaded, headTrace⟩ := build_transcript c
  obtain ⟨setup, called, setupTrace⟩ := wrapper_call .hash before ready.pc loaded ready.running
  have code := path.keeps_code (framed_loaded c .sha)
  have init := path.append called
  cases speed : image.fast with
  | false =>
    have resources := hash_resources ready speed code
    have atEntry : (CallSite.hash.entry image base before).pc = shaBase image base := rfl
    have live : (CallSite.hash.entry image base before).status = .Running := ready.running
    have work : TranscriptOutput (CallSite.hash.entry image base before).mem
        ((CallSite.hash.entry image base before).readReg64 .x0) c.args := by
      rw [(hash_regs ready).1]
      exact ready.bytes
    obtain ⟨hashed, events, result⟩ := hash_body c.args _ _ atEntry live c.geometry.shaLength work resources
    have value := Crypto.Kzg.Challenge.ARM64.digest_from_memory _ _ _ result.digest
    rw [(hash_regs ready).2.1] at value
    have pathSha := sha_in_linked_image speed result
    have ran := HashRun.scalar (c := c) speed pathSha result
    have joined := init.append pathSha
    have access := joined.borrowed_accesses (framed_permissions c)
    obtain ⟨serial, lifted, same, frame⟩ := restore_linked_path joined origin seen
    obtain ⟨actual, scheduled, cpu, cells⟩ := lifted.scheduled_owned env access tick start registers agree
    refine ⟨before, hashed, head ++ setup, events, serial, actual,
      ⟨ready, init, by rw [headTrace, setupTrace], ran, ran.result ready init, value⟩,
      same, frame, ?_, cpu, cells, access⟩
    simpa only [Started, speed, Bool.false_eq_true, if_false] using lift_schedule scheduled fpcr
  | true =>
    obtain ⟨entry, entered, projected, untouched⟩ := restore_linked_path init origin seen
    have res := real_resources (c := c) (fast_resources ready speed code) projected
      (by simpa only [text, speed, if_true] using entered.keeps_code loadedSha)
    obtain ⟨final, trace, ran⟩ := Accelerated.invoke res
    have observed := HashRun.sha (c := c) speed projected res ran
    have access := init.borrowed_accesses (framed_permissions c)
    obtain ⟨initial, first, regs, mem⟩ := entered.scheduled_owned env access tick start registers agree
    obtain ⟨actual, scheduled, cpu, cells, allowed⟩ :=
      Accelerated.schedule ran.hash env ran.held ran.owned (tick + (head ++ setup).length) initial regs mem
    refine ⟨before, view c.scope final, head ++ setup, trace.map Crypto.ARM64.SHA.Event.observation,
      final, actual, ⟨ready, init, by rw [headTrace, setupTrace], observed, observed.result ready init,
        (Crypto.Kzg.Challenge.ARM64.real_digest _ _ _).trans ran.digest⟩, rfl, ?_, ?_, cpu, cells, ?_⟩
    · intro p outside
      have stackAway : ¬(Accelerated.nested c.cpu.sp).Contains p := fun hit => outside
        (res.stackBorrow p (regionSlice_inside _ _ _ (Crypto.HMACSHA256.stackRegion_valid _ _ res.available)
          (by change _ ≤ 512; decide) _ hit))
      have digestAway : ¬(c.args.digest (c.cpu.readReg64 .x2)).Contains p := fun hit => outside
        (res.workBorrow p (digest_inside res.workValid p hit))
      exact (ran.frame p stackAway digestAway).trans (untouched p outside)
    · simp only [Started, speed, if_true, List.length_map]
      refine ⟨initial, trace, lift_schedule first fpcr, ?_, rfl⟩
      simp only [Crypto.ARM64.SHA.runScheduledFramed, scheduled, Option.map_some]
    · intro e hit
      rcases List.mem_append.mp hit with early | hash
      · exact access e early
      · obtain ⟨event, member, rfl⟩ := List.mem_map.mp hash
        exact allowed event member

#print axioms schedule_head

end Crypto.Kzg.CellChallenge.ARM64
