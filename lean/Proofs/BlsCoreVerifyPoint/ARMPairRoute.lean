import Proofs.BlsCoreVerifyPoint.ARMPairGrant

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

open Crypto.BlsPairingCheck (Pair)

variable {xs : List Pair}
open Crypto.BlsPairingCheck.ARM64 (Path instructionBound)

theorem Entry.pairing (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Published l msg base a s) (y : Published l msg base b t)
    (left : PairSite l (stack a) (entered .pair s)) (rightSite : PairSite l (stack b) (entered .pair t))
    (key : BlsG1Double.readPoint (memory a) l.point = BlsG1Double.readPoint (memory b) l.point)
    (sig : wire l (memory a) = wire l (memory b))
    (same : (a.sp) = (b.sp)) :
    ∃ front body u v, List.length front ≤ 6 ∧
      List.length body ≤ instructionBound 2 ∧
      LinkedExecution (imageAt base) s front (entered .pair s) ∧ LinkedExecution (imageAt base) t front (entered .pair t) ∧
      Path (entered .pair s).pc (entered .pair s) body u ∧
      Path (entered .pair t).pc (entered .pair t) body v ∧
      Crypto.BlsPairingCheck.ARM64.Outcome (entered .pair s) u (packet l (memory s)) ∧
      Crypto.BlsPairingCheck.ARM64.Outcome (entered .pair t) v (packet l (memory s)) ∧
      AtExit l msg base a u ∧ AtExit l msg base b v := by
  obtain ⟨front,n,i,j⟩ := x.progress.jump_pair p q .pair y.progress same
  have other := y.data
  rw [← key,← sig] at other
  have eq := x.data.same other x.exactPoint y.exactPoint
  have lft := x.arrive p
  have rgt := y.arrive q
  rw [← eq] at rgt
  obtain ⟨u,v,body,k,r,w,o,z⟩ := Crypto.BlsPairingCheck.ARM64.serial (lft.begin p left)
    (rgt.begin q rightSite) (lft.same rgt same) (lft.inputs left) (rgt.inputs rightSite)
  rw [lft.buffers_eq] at k
  exact ⟨front,body,u,v,n,k,i,j,r,w,o,z,lft.finish p r o,rgt.finish q w z⟩

#print axioms Entry.pairing

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
