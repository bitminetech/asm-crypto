import Proofs.BlsCoreVerifyPoint.X86PairGrant

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.BlsSkToPk.X86_64 (WordGrants)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

open Crypto.BlsPairingCheck (Pair)
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

variable {xs : List Pair}
open Crypto.BlsPairingCheck.X86_64 (Path instructionBound)

theorem Entry.pairing (p : Entry l msg dst base hasADX auth a) (q : Entry l msg dst base hasADX auth b)
    (x : Published l msg base a s) (y : Published l msg base b t)
    (left : PairSite l (stack a) auth (entered hasADX .pair s)) (rightSite : PairSite l (stack b) auth (entered hasADX .pair t))
    (key : BlsG1Double.readPoint (memory a) l.point = BlsG1Double.readPoint (memory b) l.point)
    (sig : wire l (memory a) = wire l (memory b))
    (same : (a.regs.get .rsp) = (b.regs.get .rsp)) :
    ∃ front body u v, List.length front ≤ 6 ∧
      List.length body ≤ instructionBound 2 ∧
      LinkedReplay (profileWrapperFamily hasADX base) auth s front (entered hasADX .pair s) ∧ LinkedReplay (profileWrapperFamily hasADX base) auth t front (entered hasADX .pair t) ∧
      Path (entered hasADX .pair s) auth (entered hasADX .pair s) body u ∧
      Path (entered hasADX .pair t) auth (entered hasADX .pair t) body v ∧
      Crypto.BlsPairingCheck.X86_64.Outcome (entered hasADX .pair s) u (packet l (memory s)) ∧
      Crypto.BlsPairingCheck.X86_64.Outcome (entered hasADX .pair t) v (packet l (memory s)) ∧
      AtExit l msg base a u ∧ AtExit l msg base b v := by
  obtain ⟨front,n,i,j⟩ := x.progress.jump_pair p q .pair y.progress same
  have other := y.data
  rw [← key,← sig] at other
  have eq := x.data.same other x.exactPoint y.exactPoint
  have lft := x.arrive p
  have rgt := y.arrive q
  rw [← eq] at rgt
  obtain ⟨u,v,body,k,r,w,o,z⟩ := Crypto.BlsPairingCheck.X86_64.serial (lft.begin p left)
    (rgt.begin q rightSite) (lft.same rgt same) (lft.inputs left) (rgt.inputs rightSite)
  rw [lft.buffers_eq] at k
  exact ⟨front,body,u,v,n,k,i,j,r,w,o,z,lft.finish p r o,rgt.finish q w z⟩

#print axioms Entry.pairing

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
