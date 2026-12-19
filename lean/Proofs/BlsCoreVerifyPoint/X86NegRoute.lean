import Proofs.BlsCoreVerifyPoint.X86NegResult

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

open Crypto.BlsG1Neg.X86Profiles
open Crypto.BlsG1Neg.ARM64 (pointAt wholePoint coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (aligned_plus)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)

open Crypto.Kzg.G1Fft.X86_64.Session.Neg (Route Serial restrict cost)
variable {e : List Event} {i : Crypto.BlsG1Neg.X86Profiles.Caller fast base}

theorem key_pair (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (m : Materials l base auth a) (n : Materials l base right b)
    (h : Progress l msg base a s 87) (j : Progress l msg base b t 87)
    (x : Checked l (wire l (memory a)) (memory s)) (y : Checked l (wire l (memory b)) (memory t))
    (same : (a.regs.get .rsp) = (b.regs.get .rsp)) :
    ∃ e u v, List.length e ≤ 79 ∧ LinkedReplay (profileWrapperFamily fast base) auth s e u ∧ LinkedReplay (profileWrapperFamily fast base) right t e v ∧
      KeyCopied l msg base a u ∧ KeyCopied l msg base b v := by
  obtain ⟨e,u,v,k,i,r,lft,rgt⟩ := move_pair p q m n .key h j same
  exact ⟨e,u,v,k,i,r,lft.key p x h,rgt.key q y j⟩

theorem Entry.negate (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (h : KeyCopied l msg base a s) (j : KeyCopied l msg base b t)
    (left : NegSite fast (negBase fast base) auth (entered fast .negate s)) (rightSite : NegSite fast (negBase fast base) right (entered fast .negate t))
    (same : (a.regs.get .rsp) = (b.regs.get .rsp)) :
    ∃ front body u v, List.length front ≤ 6 ∧ List.length body ≤ cost ∧
      LinkedReplay (profileWrapperFamily fast base) auth s front (entered fast .negate s) ∧ LinkedReplay (profileWrapperFamily fast base) right t front (entered fast .negate t) ∧
      NegRun fast (negBase fast base) auth (entered fast .negate s) body u ∧
      NegRun fast (negBase fast base) right (entered fast .negate t) body v ∧
      Negated l msg base a u ∧ Negated l msg base b v := by
  obtain ⟨front,n,i,r⟩ := h.progress.jump_pair p q .negate j.progress same
  obtain ⟨body,u,v,k,lft,rgt,x,y⟩ := negate_pair p q (h.launch p) (j.launch q) left rightSite same
  exact ⟨front,body,u,v,n,k,i,r,lft,rgt,x,y⟩

#print axioms key_pair
#print axioms Entry.negate

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
