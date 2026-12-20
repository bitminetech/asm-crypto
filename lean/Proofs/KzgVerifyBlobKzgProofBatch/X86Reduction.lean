import Proofs.KzgChallenge.X86Digest

import Proofs.KzgVerifyBlobKzgProofBatch.X86RandomSite

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reduction
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Crypto.Kzg.Challenge.X86_64
open Crypto.Kzg.FrFromDigest.X86_64 (scope outputRegion ownedStack finished Invocation)
open Crypto.Kzg.FrFromDigest (digestAt referenceBytes)
open EthLib.Base.ByteOrder (toLE)


abbrev Log := List Event

structure Grant (base : Address) (s : Cpu) where
  callee : Invocation base
  original : callee.cpu = s

variable {base : Address} {s t u z : Cpu} {l k : Log} {r : Region}

def Run (g : Grant base s) (l : Log) (u : Cpu) :=
  Digest.Execution g.callee l ∧ u = finished g.callee.cpu

theorem invoke (g : Grant base s) : ∃ l u, Run g l u := by
  obtain ⟨trace,ran⟩ := Digest.execute g.callee
  exact ⟨trace,_,ran,rfl⟩

variable {g : Grant base s} {j : Grant base t}

theorem Run.public (h : Run g l u) (b : Run j k z) (stack : PointArgs.sp s = PointArgs.sp t)
    (src : s.regs.get .rdi = t.regs.get .rdi) (dst : s.regs.get .rsi = t.regs.get .rsi)
    (link : s.mem.readSize .q (PointArgs.sp s) = t.mem.readSize .q (PointArgs.sp t)) : l = k := by
  apply Digest.observations_equal h.1 b.1
  rw [Crypto.Kzg.FrFromDigest.X86_64.SamePublic,g.original,j.original]
  exact ⟨stack,src,dst,link⟩

theorem Run.result (h : Run g l u) :
    u.rip = s.mem.readSize .q (PointArgs.sp s) ∧ PointArgs.sp u = PointArgs.sp s + 8#64 ∧
    toLE 32 (BatchInverse.residue (byteView u.mem) (s.regs.get .rsi)) =
      referenceBytes (digestAt (byteView s.mem) (s.regs.get .rdi)) := by
  obtain ⟨ran,rfl⟩ := h
  rcases g with ⟨child,rfl⟩
  rw [Serializer.residue_view]
  exact ⟨ran.result.pc,ran.result.stack,ran.result.value⟩

theorem Run.writes (h : Run g l u) (dst : s.regs.get .rsi = (Transcript.randomSlot r).base)
    (away : (Crypto.Kzg.FrFromDigest.X86_64.ownedStack s).Disjoint r) :
    Transcript.Writes r 524288 32 (byteView s.mem) (byteView u.mem) := by
  have eq : outputRegion s = Transcript.randomSlot r := congrArg (fun p => (⟨p,32⟩ : Region)) dst
  intro p hit out
  have no : ¬(scope base s).exclusive p := by
    have a : ¬(Crypto.Kzg.FrFromDigest.X86_64.ownedStack s).Contains p := fun bad => away p ⟨bad,hit⟩
    have b : ¬(outputRegion s).Contains p := by rw [eq];exact out
    exact fun bad => bad.elim a b
  obtain ⟨ran,rfl⟩ := h
  rcases g with ⟨child,rfl⟩
  have kept := ran.linked.keeps_unwritable p (fun w => no w.2)
  exact congrArg (fun b => some (none,b)) kept

theorem Run.bound (h : Run g l u) : l.length ≤ Crypto.Kzg.FrFromDigest.X86_64.stepBound := by
  exact h.1.steps.le

#print axioms invoke
#print axioms Run.public
#print axioms Run.result
#print axioms Run.writes
#print axioms Run.bound
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reduction
