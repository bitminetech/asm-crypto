import Proofs.BlsCoreVerifyPoint.RISCVPairGrant

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}


open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

open Crypto.BlsPairingCheck (Pair)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
variable {sc rc : BorrowScope}

variable {xs : List Pair}
open Crypto.BlsPairingCheck.RISCV64 (Path instructionBound)

theorem Entry.pairing (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Published l msg base a s) (y : Published l msg base b t)
    (left : PairSite l (stack a) sc (entered .pair base s)) (rightSite : PairSite l (stack b) sc (entered .pair base t))
    (key : BlsG1Double.readPoint (memory a) l.point = BlsG1Double.readPoint (memory b) l.point)
    (sig : wire l (memory a) = wire l (memory b))
    (same : (a.reg 2#5) = (b.reg 2#5)) :
    ∃ front body u v, List.length front ≤ 7 ∧
      List.length body ≤ instructionBound 2 ∧
      Replay base s front (entered .pair base s) ∧ Replay base t front (entered .pair base t) ∧
      Path (entered .pair base s) sc (entered .pair base s) body u ∧
      Path (entered .pair base t) sc (entered .pair base t) body v ∧
      Crypto.BlsPairingCheck.RISCV64.Outcome (entered .pair base s) u (packet l (memory s)) ∧
      Crypto.BlsPairingCheck.RISCV64.Outcome (entered .pair base t) v (packet l (memory s)) ∧
      AtExit l msg base a u ∧ AtExit l msg base b v := by
  obtain ⟨front,n,i,j⟩ := x.progress.jump_pair p q .pair y.progress same
  have other := y.data
  rw [← key,← sig] at other
  have eq := x.data.same other x.exactPoint y.exactPoint
  have lft := x.arrive p
  have rgt := y.arrive q
  rw [← eq] at rgt
  obtain ⟨u,v,body,k,r,w,o,z⟩ := Crypto.BlsPairingCheck.RISCV64.serial (lft.begin p left)
    (rgt.begin q rightSite) (lft.same rgt same) (lft.inputs left) (rgt.inputs rightSite)
  rw [lft.buffers_eq] at k
  exact ⟨front,body,u,v,n,k,i,j,r,w,o,z,lft.finish p r o,rgt.finish q w z⟩

#print axioms Entry.pairing

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
