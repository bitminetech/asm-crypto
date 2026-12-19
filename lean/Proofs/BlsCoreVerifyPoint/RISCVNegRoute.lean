import Proofs.BlsCoreVerifyPoint.RISCVNegResult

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

open Crypto.BlsG1Neg.RISCV64Actual
open Crypto.BlsG1Neg.ARM64 (pointAt wholePoint coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (aligned_plus)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.BlsG2Uncompress.RISCV64 (poly_stable)

open Crypto.Kzg.G1Fft.RISCV64.Session.Neg (Route Serial cost)
variable {e : List (List Access)} {i : Crypto.BlsG1Neg.RISCV64Actual.Invocation base}

theorem key_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (m : Materials l base a) (n : Materials l base b)
    (h : Progress l msg base a s 70) (j : Progress l msg base b t 70)
    (x : Checked l (wire l (memory a)) (memory s)) (y : Checked l (wire l (memory b)) (memory t))
    (same : (a.reg 2#5) = (b.reg 2#5)) :
    ∃ e u v, List.length e ≤ 115 ∧ Replay base s e u ∧ Replay base t e v ∧
      KeyCopied l msg base a u ∧ KeyCopied l msg base b v := by
  obtain ⟨e,u,v,k,i,r,lft,rgt⟩ := move_pair p q m n .key h j same
  exact ⟨e,u,v,k,i,r,lft.key p x h,rgt.key q y j⟩

theorem Entry.negate (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : KeyCopied l msg base a s) (j : KeyCopied l msg base b t)
    (left : NegSite (negBase base) (entered .negate base s)) (rightSite : NegSite (negBase base) (entered .negate base t))
    (same : (a.reg 2#5) = (b.reg 2#5)) :
    ∃ front body u v, List.length front ≤ 7 ∧ List.length body ≤ cost ∧
      Replay base s front (entered .negate base s) ∧ Replay base t front (entered .negate base t) ∧
      NegRun (negBase base) (entered .negate base s) body u ∧
      NegRun (negBase base) (entered .negate base t) body v ∧
      Negated l msg base a u ∧ Negated l msg base b v := by
  obtain ⟨front,n,i,r⟩ := h.progress.jump_pair p q .negate j.progress same
  obtain ⟨body,u,v,k,lft,rgt,x,y⟩ := negate_pair p q (h.launch p) (j.launch q) left rightSite same
  exact ⟨front,body,u,v,n,k,i,r,lft,rgt,x,y⟩

#print axioms key_pair
#print axioms Entry.negate

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
