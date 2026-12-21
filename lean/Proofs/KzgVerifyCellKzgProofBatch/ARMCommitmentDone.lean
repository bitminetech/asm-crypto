import Proofs.KzgVerifyCellKzgProofBatch.ARMCommitmentLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Commitments
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open Arm64 (State)
open Table (Prefix Points destination)
open EthLib.Cryptography.Kzg (KZGCommitment validateKzgG1Point)
open VerifyBlobKzgProofBatch (Point)
open Crypto.Kzg.G1Fft (HasPoint)
open Validate

variable {c : Context} {l : Layout} {v : Input} {s t u : State} {p : Prefix}
  {key : KZGCommitment} {x : Point}

open Entrance.Search (Permissions resumed)
open Entrance.Arrays (Keep)
open Crypto.KzgValidateG1.ARM64 (instructionBound)
open Crypto.ARM64.Imported (InstructionObservation)

structure Completed (c : Context) (l : Layout) (v : Input) (t : State) (p : Prefix) (s : State) : Prop where
  state : RowState l v t p p.size s
  points : Points l v p s.mem
  count : p.size = v.commitments.size
  parsed : v.commitments.zipIdx.mapM readCommitment = .ok p.rows.toArray
  pc : s.pc = c.base + BitVec.ofNat 64 (site .commitments).stop
  image : Installed c s
  live : s.status = .Running

structure Invalid (c : Context) (v : Input) (t s : State) : Prop where
  ref : reference v = (13,none)
  code : s.readReg64 .x0 = 13
  pc : s.pc = c.base + BitVec.ofNat 64 (Entrance.Blocks.offset .restore)
  sp : s.sp = (stack t).body
  image : Installed c s
  live : s.status = .Running

variable {j : Journal} {first : State}

theorem Loop.success (h : Loop c l v t first j (some p) s) :
    Completed c l v t p s ∧ Keep first s := by
  cases h with
  | complete prev done path =>
    have here := prev.active.here
    obtain ⟨count,parsed,pc⟩ := here.done (Nat.not_lt.mpr done.ge)
    have keep := here.cursor.frame.1
    exact ⟨⟨here.test.1,here.test.2,count,parsed,pc,
      Entrance.Blocks.keep path here.cursor.image,
      keep.2.2.2.2.2.2.2.2.2.trans here.cursor.live⟩,prev.keep.trans keep⟩

theorem Loop.failure (h : Loop c l v t first j none s) : Invalid c v t s := by
  cases h with
  | error _ last =>
    obtain ⟨err,code,pc,sp⟩ := last.failed
    cases last with
    | bad _ post _ fail _ =>
      obtain ⟨_,_,_,mem,live⟩ := fail.effect
      exact ⟨err,code,pc,sp,Entrance.Blocks.sameImage post.branch.image mem,live⟩

theorem Completed.restart (h : Completed c l v t p s) :
    Counter.At c (.restart false) s :=
  ⟨h.pc,h.image,h.live⟩

#print axioms Loop.success
#print axioms Loop.failure
#print axioms Completed.restart
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Commitments
