import Proofs.KzgVerifyCellKzgProofBatch.X86CommitmentLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix Points destination)
open EthLib.Cryptography.Kzg (KZGCommitment validateKzgG1Point)
open VerifyBlobKzgProofBatch (Point)
open Crypto.Kzg.G1Fft (HasPoint)
open Validate

variable {c : Context} {l : Layout} {v : Input} {s t u : Cpu} {p : Prefix}
  {key : KZGCommitment} {x : Point}

open Entrance.Search (Permissions resumed)
open Entrance.Arrays (Keep)
open Crypto.KzgValidateG1.X86_64 (instructionBound)
open Crypto.X86_64 (Event)

structure Completed (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix) (s : Cpu) : Prop where
  state : RowState l v t p p.size s
  points : Points l v p (byteView s.mem)
  count : p.size = v.commitments.size
  parsed : v.commitments.zipIdx.mapM readCommitment = .ok p.rows.toArray
  pc : s.rip = c.base + BitVec.ofNat 64 (site .commitments).stop
  image : Installed c s
  live : s.ms = none

structure Invalid (c : Context) (v : Input) (t s : Cpu) : Prop where
  ref : reference v = (13,none)
  code : s.regs.get .rax = 13
  pc : s.rip = c.base + BitVec.ofNat 64 (Entrance.Blocks.offset .restore)
  sp : s.regs.get .rsp = (stack t).body
  image : Installed c s
  live : s.ms = none

variable {j : Journal} {first : Cpu}

theorem Loop.success (h : Loop c l v t first j (some p) s) :
    Completed c l v t p s ∧ Keep first s := by
  cases h with
  | complete prev done path =>
    have here := prev.active.here
    obtain ⟨count,parsed,pc⟩ := here.done (Nat.not_lt.mpr done.ge)
    have keep := here.cursor.frame.1
    exact ⟨⟨here.test.1,here.test.2,count,parsed,pc,
      path.keeps_code c.text here.cursor.image,
      keep.2.2.2.2.2.2.2.trans here.cursor.live⟩,prev.keep.trans keep⟩

theorem Loop.failure (h : Loop c l v t first j none s) : Invalid c v t s := by
  cases h with
  | error _ last =>
    obtain ⟨err,code,pc,sp⟩ := last.failed
    cases last with
    | bad _ post _ fail _ =>
      obtain ⟨_,_,_,mem,live⟩ := fail.effect
      exact ⟨err,code,pc,sp,Entrance.Blocks.sameImage post.branch.image mem,live⟩

theorem Completed.restart (h : Completed c l v t p s)
    (target : canonical (c.base + 574#64) = true)
    (rights : Entrance.Native.Rights c.auth s reset) :
    Counter.At c (.restart false) s :=
  ⟨h.pc,h.image,h.live,target,rights⟩

#print axioms Loop.success
#print axioms Loop.failure
#print axioms Completed.restart
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments
