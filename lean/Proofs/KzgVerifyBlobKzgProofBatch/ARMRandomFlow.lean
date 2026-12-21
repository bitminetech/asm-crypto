import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomRights
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)

local notation "Machine" => Crypto.ARM64.CallFrame.State


variable {ctx : Context} {s t u : State} {e f : Log} {ops : Events}

variable {child : Extension ctx}

open Crypto.ARM64.SHA (Event)
open Crypto.HMACSHA256.ARM64 (acceleratedKeySHAEnvironment)
open Crypto.Kzg.FrFromDigest.ARM64 (imageAt)

inductive Randomizing (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | scalar {i x e y} (slow : HashStage.fast ctx = false)
      (run : FramedSchedule (NativeHash.scalarImage (HashStage.target ctx))
        env modelStep (modelEnvironment env) i x e y) : Randomizing ctx env i x e y
  | hardware {i x y trace} (fast : HashStage.fast ctx = true)
      (run : Crypto.ARM64.SHA.runScheduledFramed (HashStage.target ctx)
        (acceleratedKeySHAEnvironment env) (List.length trace) i x = some (y,trace)) :
      Randomizing ctx env i x (trace.map Event.observation) y
  | reduce {i x e y}
      (run : FramedSchedule (imageAt (Reduction.target ctx))
        env modelStep (modelEnvironment env) i x e y) : Randomizing ctx env i x e y

theorem randomHash {auth : Authority} {msg : Crypto.Reference.ByteList}
    (accept : Contains child (Randomizing ctx)) (g : Rights ctx s)
    (h : NativeHash.Run (HashStage.target ctx) msg auth (HashStage.fast ctx) s t e) :
    Flow ctx child s e t := by
  cases h with
  | scalar slow run =>
    exact .linked g (.abi run.abi) (NativeHash.shaLinked run) (fun env {_ _ _} r => accept env (.scalar slow r))
  | @hardware trace fast run =>
    obtain ⟨kept,foot,allowed⟩ := run.rights g.perm
    have res := run.result
    refine ⟨(fun _ => ⟨congrFun res.saved 0,res.vectors,fun bad => Bool.noConfusion bad,
      res.fpStatus,res.threadPointer⟩),⟨kept⟩,?_,?_⟩
    · intro ev hit
      obtain ⟨op,member,rfl⟩ := List.mem_map.mp hit
      exact allowed op member
    · intro env fp tick x cpu cells
      obtain ⟨y,ran,regs,mem⟩ := run.observed.run_scheduled foot (acceleratedKeySHAEnvironment env) tick x cpu cells
      refine ⟨y,.call (accept env (.hardware (trace := trace) fast ?_)),regs,mem⟩
      simp only [Crypto.ARM64.SHA.runScheduledFramed,ran,Option.map_some]

theorem randomReduce {site : Reduction.Grant (Reduction.target ctx) s}
    (accept : Contains child (Randomizing ctx)) (g : Rights ctx s) (run : Reduction.Run site e t) :
    Flow ctx child s e t :=
  .linked g (.abi (Crypto.Kzg.Challenge.ARM64.Digest.result_control run).2.2)
    (NativeHash.reduced run) (fun env {_ _ _} r => accept env (.reduce r))

#print axioms randomHash
#print axioms randomReduce
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
