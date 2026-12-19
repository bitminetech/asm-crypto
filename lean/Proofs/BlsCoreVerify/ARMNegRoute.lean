import Proofs.BlsCoreVerify.ARMNegResult

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerify.Image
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

theorem Entry.negate (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : ValidatedKey l msg base a s) (j : ValidatedKey l msg base b t)
    (left : NegSite (negBase base) (entered .negate s)) (rightSite : NegSite (negBase base) (entered .negate t))
    (same : (a.sp) = (b.sp)) :
    ∃ front body u v, List.length front ≤ 6 ∧ List.length body ≤ cost ∧
      LinkedExecution (imageAt base) s front (entered .negate s) ∧ LinkedExecution (imageAt base) t front (entered .negate t) ∧
      NegRun (negBase base) (entered .negate s) body u ∧
      NegRun (negBase base) (entered .negate t) body v ∧
      Negated l msg base a u ∧ Negated l msg base b v := by
  obtain ⟨front,n,i,r⟩ := h.progress.jump_pair p q .negate j.progress same
  obtain ⟨body,u,v,k,lft,rgt,x,y⟩ := negate_pair p q (h.launch p) (j.launch q) left rightSite same
  exact ⟨front,body,u,v,n,k,i,r,lft,rgt,x,y⟩

#print axioms Entry.negate

end Crypto.BlsCoreVerify.ARM64.Stages
