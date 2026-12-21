import Proofs.KzgVerifyCellKzgProofBatch.RISCVCommitmentLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Commitments
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open Crypto.RISCV64 (CPU)
open Table (Prefix Points destination)
open EthLib.Cryptography.Kzg (KZGCommitment validateKzgG1Point)
open VerifyBlobKzgProofBatch (Point)
open Crypto.Kzg.G1Fft (HasPoint)
open Validate
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)

variable {c : Context} {l : Layout} {v : Input} {s t u : CPU} {p : Prefix}
  {key : KZGCommitment} {x : Point}

open Entrance.Search (Permissions resumed)
open Entrance.Arrays (Keep)
open Crypto.KzgValidateG1.RISCV64 (instructionBound Event scopeAt)
open Crypto.RISCV64 (Access MemorySchedule)
open Crypto.RISCV64.SailPort

structure Completed (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix) (s : CPU) : Prop where
  state : RowState l v t p p.size s
  points : Points l v p s.mem
  count : p.size = v.commitments.size
  parsed : v.commitments.zipIdx.mapM readCommitment = .ok p.rows.toArray
  pc : s.pc = c.base + BitVec.ofNat 64 (site .commitments).stop
  image : Installed c s

structure Invalid (c : Context) (v : Input) (t s : CPU) : Prop where
  ref : reference v = (13,none)
  code : s.reg 10 = 13
  pc : s.pc = c.base + BitVec.ofNat 64 (Entrance.Blocks.offset .restore)
  sp : s.reg 2 = (stack t).body
  image : Installed c s

variable {j : Journal} {first : CPU}

theorem Loop.success (h : Loop c l v t first j (some p) s) :
    Completed c l v t p s ∧ Keep first s := by
  cases h with
  | complete prev done path =>
    have here := prev.active.here
    obtain ⟨count,parsed,pc⟩ := here.done (Nat.not_lt.mpr done.ge)
    have keep := here.cursor.frame.1
    exact ⟨⟨here.test.1,here.test.2,count,parsed,pc,
      Entrance.Blocks.keep path here.cursor.image⟩,prev.keep.trans keep⟩

theorem Loop.failure (h : Loop c l v t first j none s) : Invalid c v t s := by
  cases h with
  | error _ last =>
    obtain ⟨err,code,pc,sp⟩ := last.failed
    cases last with
    | bad _ post _ fail _ =>
      obtain ⟨_,_,_,mem⟩ := fail.effect
      exact ⟨err,code,pc,sp,Entrance.Blocks.sameImage post.branch.image mem⟩

theorem Completed.restart (h : Completed c l v t p s) :
    Counter.At c (.restart false) s :=
  ⟨h.pc,h.image⟩

#print axioms Loop.success
#print axioms Loop.failure
#print axioms Completed.restart
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Commitments
