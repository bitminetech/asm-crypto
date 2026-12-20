import Proofs.KzgChallenge.ARMFull
import Proofs.KzgChallenge.ARMMemory
import Proofs.KzgVerifyBlobKzgProof.Annotate

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsFp12Mul.ARM64 (view restore_linked_path)
open Crypto.HMACSHA256 (regionSlice_inside)

variable {image : Image} {base : Word} {c : Invocation image base}



open Crypto.BlsHashToG2Point (Retained)

theorem retain_read {m n : Arm64.Memory}
    (keep : ∀ p, m.canRead p 1 = true → n.canRead p 1 = true) (p : Address) (k : Nat)
    (h : m.canRead p k = true) : n.canRead p k = true := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
      Bool.and_eq_true] at h
    have first := keep p (by
      simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
        Bool.and_true,Bool.and_eq_true]
      exact ⟨h.1.1,h.2.1⟩)
    have rest := ih (p+1#64) (by
      simp only [Arm64.Memory.canRead,Bool.and_eq_true]
      exact ⟨h.1.2,h.2.2⟩)
    simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
      Bool.and_true,Bool.and_eq_true] at first rest ⊢
    exact ⟨⟨first.1,rest.1⟩,first.2,rest.2⟩

inductive Computing (image : Image) (base : Word) :
    State → List InstructionObservation → State → Prop where
  | scalar {s t e} (slow : image.fast = false)
      (run : LinkedExecution (text image base) s e t) : Computing image base s e t
  | accelerated {s t u e f} (fast : image.fast = true)
      (init : LinkedExecution (text image base) s e u)
      (run : Crypto.ARM64.SHA.ObservedSteps (address image base .hash) u t f true) :
      Computing image base s (e ++ f.map Crypto.ARM64.SHA.Event.observation) t

theorem Computing.access {s t e} (h : Computing image base s e t) : Retained s.mem t.mem := by
  cases h with
  | scalar _ run => exact ⟨funext run.keeps_permissions,linked_readable run⟩
  | accelerated _ init run =>
    have g := Accelerated.grants run
    exact ⟨funext fun p => (g p).1.trans (init.keeps_permissions p),
      fun p k r => retain_read (fun q => (g q).2) p k (linked_readable init p k r)⟩

theorem compute_head {copied hashed : State} {head sha : List InstructionObservation}
    (init : LinkedExecution (text image base) c.cpu head (hashEntry image base copied))
    (run : HashRun c copied head hashed sha) :
    ∃ serial, Computing image base c.original (head ++ sha) serial ∧
      hashed = view (scope image base c.cpu) serial ∧
      ∀ p, ¬(scope image base c.cpu).exclusive p → serial.mem.cells p = c.original.mem.cells p := by
  cases run with
  | scalar slow path result =>
    obtain ⟨serial,lifted,same,frame⟩ := restore_linked_path (init.append path) c.original c.projected
    exact ⟨serial,.scalar slow lifted,same,frame⟩
  | @sha entry final trace fast entered untouched projected res ran =>
    refine ⟨final,.accelerated fast entered ran.hash.observed,rfl,?_⟩
    · intro p outside
      have stackAway : ¬(Accelerated.nested c.cpu.sp).Contains p := fun hit => outside
        (res.stackBorrow p (regionSlice_inside _ _ _ (Crypto.HMACSHA256.stackRegion_valid _ _ res.available)
          (by change _ ≤ 512; decide) _ hit))
      have digestAway : ¬(hashOutput (scratchData c.cpu)).Contains p := fun hit => outside
        (res.workBorrow p (regionSlice_inside _ _ _ res.workValid (by change _ ≤ 131232; decide) _ hit))
      exact (ran.frame p stackAway digestAway).trans (untouched p outside)

structure BlobRun (v : Full image base) (out : State) (events : List InstructionObservation) : Prop where
  trace : Trace v.project events
  path : ∃ a b u, events = a ++ b ∧ Computing image base v.cpu a u ∧
    LinkedExecution (text image base) u b out
  result : Full.Result v out
  bound : events.length ≤ fullBound image base v.cpu
  frame : ∀ p, ¬(scope image base v.cpu).exclusive p → out.mem.cells p = v.cpu.mem.cells p
  access : Retained v.cpu.mem out.mem

theorem Full.blob_run (c : Full image base) : ∃ out events, BlobRun c out events := by
  obtain ⟨copied, hashed, head, sha, hash⟩ := wrapper_runs_hash c.project
  obtain ⟨before, args, digest, returned⟩ := wrapper_runs_digest hash
  obtain ⟨small, path, bound, result⟩ := finish_run returned
  obtain ⟨serialHash, first, seen, outsideHash⟩ := compute_head hash.prepare hash.hash
  obtain ⟨serial, ran, exactView, frame⟩ :=
    restore_linked_path (scope := scope image base c.cpu) path serialHash seen
  have original : Full.Result c serial := by
    rw [exactView] at result
    refine ⟨result.success, ?_, result.returned, result.live,
      ⟨result.abi.nonvolatile, result.abi.stack, result.abi.vectors, result.abi.scalar,
       result.abi.fpsr, result.abi.threadPointer⟩, ?_⟩
    · have bytes := result.value
      simp only [Crypto.BlsFp12Mul.ARM64.view_mem, Digest.readLimbs_view] at bytes
      exact bytes
    · intro p _ outside
      exact (frame p outside).trans (outsideHash p outside)
  exact ⟨serial,_,⟨copied,hashed,before,head,sha,args,digest,hash,returned,rfl⟩,
    ⟨_,_,_,by simp only [List.append_assoc],first,ran⟩,original,bound,
    fun p outside => (frame p outside).trans (outsideHash p outside),
    first.access.trans ⟨funext ran.keeps_permissions,linked_readable ran⟩⟩

#print axioms retain_read
#print axioms Computing.access
#print axioms compute_head
#print axioms Full.blob_run

end Crypto.Kzg.Challenge.ARM64
