import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMDigestConnect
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

open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.Kzg.ComputeCells.ARM64 (linked_readable linked_permissions Holds Readable)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read restricted_write)

variable {outer : BorrowScope}


open Crypto.ARM64.SHA (Event ObservedSteps)

inductive HashExecution (image : Image) (base : Word) (s : State) :
    List InstructionObservation → State → Prop where
  | scalar {e t} (slow : image.fast = false)
      (run : LinkedExecution (text image base) s e t) : HashExecution image base s e t
  | fast {e t u events} (speed : image.fast = true)
      (head : LinkedExecution (text image base) s e t)
      (hash : ObservedSteps (shaBase image base) t u events true) :
      HashExecution image base s (e ++ events.map Event.observation) u

theorem hash_execution (c : Invocation image base)
    (wide : Delegated outer c.scope) (origin : State)
    (seen : framed c.cpu = view c.scope origin)
    (loadedSha : (text image base .sha).CodeLoaded origin.mem) :
    ∃ transcript hashed head sha serial, HashPath c transcript hashed head sha ∧
      hashed = view c.scope serial ∧
      (∀ p, ¬c.scope.exclusive p → serial.mem.cells p = origin.mem.cells p) ∧
      HashExecution image base origin (head ++ sha) serial ∧
      ∀ e ∈ head ++ sha, CallAccess outer (observedAccessEvent e) := by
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
    exact ⟨before,hashed,head ++ setup,events,serial,
      ⟨ready,init,by rw [headTrace,setupTrace],ran,ran.result ready init,value⟩,
      same,frame,.scalar speed lifted,fun e h => wide.widen (access e h)⟩
  | true =>
    obtain ⟨entry, entered, projected, untouched⟩ := restore_linked_path init origin seen
    have res := real_resources (c := c) (fast_resources ready speed code) projected
      (by simpa only [text, speed, if_true] using entered.keeps_code loadedSha)
    obtain ⟨final, trace, ran⟩ := Accelerated.invoke res
    have observed := HashRun.sha (c := c) speed projected res ran
    have access := init.borrowed_accesses (framed_permissions c)
    refine ⟨before,view c.scope final,head ++ setup,trace.map Event.observation,final,
      ⟨ready,init,by rw [headTrace,setupTrace],observed,observed.result ready init,
        (Crypto.Kzg.Challenge.ARM64.real_digest _ _ _).trans ran.digest⟩,
      rfl,?_,.fast speed entered ran.hash.observed,?_⟩
    · intro p outside
      have stackAway : ¬(Accelerated.nested c.cpu.sp).Contains p := fun hit => outside
        (res.stackBorrow p (regionSlice_inside _ _ _ (Crypto.HMACSHA256.stackRegion_valid _ _ res.available)
          (by change _ ≤ 512; decide) _ hit))
      have digestAway : ¬(c.args.digest (c.cpu.readReg64 .x2)).Contains p := fun hit => outside
        (res.workBorrow p (digest_inside res.workValid p hit))
      exact (ran.frame p stackAway digestAway).trans (untouched p outside)
    · intro e hit
      rcases List.mem_append.mp hit with early | hash
      · exact wide.widen (access e early)
      · obtain ⟨event, member, rfl⟩ := List.mem_map.mp hash
        have within := Crypto.ARM64.SHA.native_directional_trace ran.hash.entry ran.hash.observed
        exact Crypto.HMACSHA256.ARM64.lift_sha_access
          (Crypto.ARM64.SHA.directional_call_access ran.hash.entry within member)
          (fun p hit => wide.protects p (ran.held p hit))
          (fun p hit => wide.exclusive p (ran.owned p hit))

#print axioms hash_execution
end Crypto.Kzg.CellChallenge.ARM64
