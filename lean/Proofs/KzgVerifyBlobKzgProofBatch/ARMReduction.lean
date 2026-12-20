import Proofs.KzgChallenge.ARMDigest
import Proofs.KzgFrFromDigest.ARMTrace
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomSite

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reduction
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Crypto.Kzg.Challenge.ARM64
open Crypto.Kzg.FrFromDigest.ARM64 (scope outputRegion stackRegion)
open Crypto.Kzg.FrFromDigest (digestAt referenceBytes)
open EthLib.Base.ByteOrder (toLE)


abbrev Log := List InstructionObservation

abbrev Grant := Digest.Passing

variable {base : Address} {s t u z : State} {l k : Log} {r : Region}

def Run (g : Grant base s) (l : Log) (u : State) :=
  Digest.Execution g l u

theorem invoke (g : Grant base s) : ∃ l u, Run g l u := by
  exact Digest.execute g

variable {g : Grant base s} {j : Grant base t}

theorem Run.public (h : Run g l u) (b : Run j k z) (stack : s.sp = t.sp)
    (src : s.readReg64 .x0 = t.readReg64 .x0) (dst : s.readReg64 .x1 = t.readReg64 .x1)
    (link : s.readReg64 .lr = t.readReg64 .lr) : l = k := by
  obtain ⟨a₀,a₁,a₂,one,eq⟩ := Digest.Execution.trace h
  obtain ⟨b₀,b₁,b₂,two,eq'⟩ := Digest.Execution.trace b
  rw [eq,eq']
  apply Crypto.Kzg.FrFromDigest.ARM64.public_trace _ one two
  exact ⟨stack,src,dst,link⟩

theorem Run.result (h : Run g l u) :
    u.pc = s.readReg64 .lr ∧ u.sp = s.sp ∧
    toLE 32 (BatchInverse.residue u.mem (s.readReg64 .x1)) =
      referenceBytes (digestAt s.mem (s.readReg64 .x0)) := by
  have control := Digest.result_control h
  exact ⟨control.1,control.2.2.stack,Digest.result_bytes h⟩

theorem Run.writes (h : Run g l u) (dst : s.readReg64 .x1 = (Transcript.randomSlot r).base)
    (away : (stackRegion s).Disjoint r) :
    Transcript.Writes r 524288 32 s.mem u.mem := by
  have eq : outputRegion s = Transcript.randomSlot r := congrArg (fun p => (⟨p,32⟩ : Region)) dst
  intro p hit out
  have no : ¬(scope base s).exclusive p := by
    have a : ¬(stackRegion s).Contains p := fun bad => away p ⟨bad,hit⟩
    have b : ¬(outputRegion s).Contains p := by rw [eq];exact out
    exact fun bad => bad.elim a b
  exact Digest.Execution.frame h p no

theorem Run.bound (h : Run g l u) : l.length ≤ 247 := by
  exact Digest.Execution.bounded h

#print axioms invoke
#print axioms Run.public
#print axioms Run.result
#print axioms Run.writes
#print axioms Run.bound
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reduction
