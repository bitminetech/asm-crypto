import Proofs.BlsCoreVerifyPoint.ARMNegSite

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

open Crypto.BlsG1Neg.ARM64 (WordGrants pairEventsSeries)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

open Crypto.BlsG1Neg.ARM64Actual
open Crypto.BlsG1Neg.ARM64 (pointAt wholePoint coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (aligned_plus)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.ARM64 (routineImage)
open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

open Crypto.Kzg.G1Fft.ARM64.Session.Neg (Route Serial cost)
variable {e : List InstructionObservation} {i : Crypto.BlsG1Neg.ARM64Actual.Invocation base}

def NegRun (base : Address) (s : State) (e : List InstructionObservation) (t : State) :=
  ∃ r : Crypto.BlsG1Neg.ARM64Actual.Invocation base, r.cpu = s ∧ Route r e t

structure NegAnswer (s t : State) : Prop where
  returned : ReturnedTo s t
  access : Retained (memory s) (memory t)
  value : BlsG1Neg.Result (readPoint (memory s) (s.readReg64 .x0)) (readPoint (memory t) (s.readReg64 .x1))
  outside : ∀ p, ¬(frameRegion s).Contains p → ¬(wholePoint (s.readReg64 .x1)).Contains p →
    (memory t).cells p = (memory s).cells p

theorem neg_access (h : Route i e t) : Retained (memory i.cpu) (memory t) := by
  obtain ⟨_,_,_,path,_,rfl⟩ := h
  exact linked_retained (Crypto.Kzg.G1Fft.ARM64.Session.Neg.arm_path path.linked)

theorem neg_answer (h : Serial i e t) : NegAnswer i.cpu t := by
  have k := h.kept
  refine ⟨⟨k.pc,k.stack,k.vals,k.count,k.roots,k.frame,k.depth,k.live⟩,
    neg_access h.path,h.value,h.outside⟩

theorem neg_native (left rightSite : Crypto.BlsG1Neg.ARM64Actual.Invocation base)
    (pub : Crypto.BlsG1Neg.ARM64Actual.SamePublic left rightSite) :
    ∃ e u v, List.length e ≤ cost ∧ NegRun base left.cpu e u ∧
      NegRun base rightSite.cpu e v ∧
      NegAnswer left.cpu u ∧ NegAnswer rightSite.cpu v := by
  obtain ⟨u,e,lrun⟩ := Crypto.Kzg.G1Fft.ARM64.Session.Neg.run left
  obtain ⟨v,f,rrun⟩ := Crypto.Kzg.G1Fft.ARM64.Session.Neg.run rightSite
  have same := lrun.path.public rrun.path pub
  subst f
  exact ⟨_,u,v,lrun.path.length,⟨left,rfl,lrun.path⟩,⟨rightSite,rfl,rrun.path⟩,
    neg_answer lrun,neg_answer rrun⟩

#print axioms neg_access
#print axioms neg_answer
#print axioms neg_native

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
