import Proofs.KzgChallenge.RISCVDigest
import Proofs.KzgChallenge.RISCVDigestPublic
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomSite

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reduction
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Crypto.Kzg.Challenge.RISCV64
open Crypto.Kzg.FrFromDigest.RISCV64 (scope outputRegion stackRegion Invocation)
open Crypto.Kzg.FrFromDigest (digestAt referenceBytes)
open EthLib.Base.ByteOrder (toLE)
open Crypto.BlsFp6Mul.RISCV64 (view)

abbrev Log := List (List Access)

structure Grant (base : Address) (s : CPU) where
  callee : Invocation base
  original : callee.cpu = view (scope base s) s

variable {base : Address} {s t u z : CPU} {l k : Log} {r : Region}

def Run (g : Grant base s) (l : Log) (u : CPU) :=
  ∃ head body tail mid middle, Digest.Run g.callee s head body tail mid middle u ∧
    l = head ++ body ++ tail

theorem invoke (g : Grant base s) : ∃ l u, Run g l u := by
  obtain ⟨head,body,tail,mid,middle,out,ran⟩ := Digest.execute g.callee g.original
  exact ⟨_,out,head,body,tail,mid,middle,ran,rfl⟩

variable {g : Grant base s} {j : Grant base t}

theorem Run.public (h : Run g l u) (b : Run j k z) (stack : s.reg 2 = t.reg 2)
    (src : s.reg 10 = t.reg 10) (dst : s.reg 11 = t.reg 11)
    (link : s.reg 1 = t.reg 1) : l = k := by
  obtain ⟨_,_,_,_,_,one,rfl⟩ := h
  obtain ⟨_,_,_,_,_,two,rfl⟩ := b
  apply Crypto.Kzg.FrFromDigest.RISCV64.paired_path_trace _ one.original two.original
  rw [Crypto.Kzg.FrFromDigest.RISCV64.SamePublic,g.original,j.original]
  exact ⟨stack,src,dst,link⟩

theorem Run.result (h : Run g l u) :
    u.pc = s.reg 1 ∧ u.reg 2 = s.reg 2 ∧
    toLE 32 (BatchInverse.residue u.mem (s.reg 11)) =
      referenceBytes (digestAt s.mem (s.reg 10)) := by
  obtain ⟨_,_,_,_,_,ran,_⟩ := h
  have control := Digest.real_control ran g.original
  exact ⟨control.1,control.2.1,Digest.real_bytes ran g.original⟩

theorem Run.writes (h : Run g l u) (dst : s.reg 11 = (Transcript.randomSlot r).base)
    (away : (stackRegion s).Disjoint r) :
    Transcript.Writes r 524288 32 s.mem u.mem := by
  have eq : outputRegion s = Transcript.randomSlot r := congrArg (fun p => (⟨p,32⟩ : Region)) dst
  intro p hit out
  have no : ¬(scope base s).exclusive p := by
    have a : ¬(stackRegion s).Contains p := fun bad => away p ⟨bad,hit⟩
    have b : ¬(outputRegion s).Contains p := by rw [eq];exact out
    exact fun bad => bad.elim b a
  obtain ⟨_,_,_,_,_,ran,_⟩ := h
  exact ran.frame p no

theorem Run.bound (h : Run g l u) : l.length ≤ Crypto.Kzg.FrFromDigest.RISCV64.stepBound := by
  obtain ⟨_,_,_,_,_,ran,rfl⟩ := h
  simp only [List.length_append,ran.original.wrapper.event_count,ran.original.inner.event_count,
    ran.original.tail.event_count,Crypto.Kzg.FrFromDigest.RISCV64.stepBound,Nat.le_refl]

#print axioms invoke
#print axioms Run.public
#print axioms Run.result
#print axioms Run.writes
#print axioms Run.bound
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reduction
