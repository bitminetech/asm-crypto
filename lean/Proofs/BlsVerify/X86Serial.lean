import Proofs.BlsVerify.X86Close
import Proofs.BlsCoreVerify.X86Serial
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}




open Crypto.BlsCoreVerify (wire publicKey)
open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

structure Same (l : Layout) (a b : Cpu) : Prop where
  sp : a.regs.get .rsp = b.regs.get .rsp
  key : publicKey l.child (memory a) = publicKey l.child (memory b)
  sig : wire l.child (memory a) = wire l.child (memory b)

variable {top : Address} {ctx : Context} {g : l.fits → Grant l.child.hash ctx top}

structure Setup (l : Layout) (msg : Input l.child.hash l.msg) (dst : Input l.child.hash DST)
    (base : Address) (auth : Authority) (g : l.fits → Grant l.child.hash ctx top) (a : Cpu) : Prop where
  entry : Entry l msg dst base hasADX auth a
  worker : ∀ fit, BlsCoreVerify.X86_64.Stages.SiteForVerify l.child msg dst (coreBase hasADX base) auth (g fit) (launch hasADX a)

inductive Journey (base : Address) (auth : Authority) (g : l.fits → Grant l.child.hash ctx top)
    (msg : Input l.child.hash l.msg) (dst : Input l.child.hash DST) :
    Cpu → List Event → Cpu → Prop where
  | wrapper {s t e} (run : LinkedReplay (profileWrapperFamily hasADX base) auth s e t) : Journey base auth g msg dst s e t
  | core {s t e} (fit : l.fits)
      (run : BlsCoreVerify.X86_64.Stages.Journey (coreBase hasADX base) auth (g fit) msg dst s e t) : Journey base auth g msg dst s e t
  | append {s u t e f} (left : Journey base auth g msg dst s e u)
      (right : Journey base auth g msg dst u f t) : Journey base auth g msg dst s (e ++ f) t

open Classical in
noncomputable def instructionBound (g : l.fits → Grant l.child.hash ctx top) :=
  if fit : l.fits then BlsCoreVerify.X86_64.Stages.instructionBound (g fit) + 22 else 20

theorem Setup.serial (p : Setup l msg dst base auth g a) (q : Setup l msg dst base auth g b)
    (pub : Same l a b) :
    ∃ e u v, List.length e ≤ instructionBound g ∧
      Journey base auth g msg dst a e u ∧ Journey base auth g msg dst b e v ∧
      Outcome l a u ∧ Outcome l b v := by
  by_cases fit : l.fits
  · obtain ⟨e,n,r,t⟩ := p.entry.prefix q.entry fit pub.sp
    have left := p.entry.worker_setup fit (p.worker fit)
    have right := q.entry.worker_setup fit (q.worker fit)
    obtain ⟨f,s,u,k,x,y,h,i⟩ := left.serial right (p.entry.worker_same q.entry fit pub.sp pub.key pub.sig)
    obtain ⟨w,d,ra,rb,ox,oy⟩ := close_pair p.entry q.entry (p.entry.accept fit h)
      (q.entry.accept fit i) pub.sp
    refine ⟨e ++ f ++ w,_,_,?_,.append (.append (.wrapper r) (.core fit x)) (.wrapper ra),
      .append (.append (.wrapper t) (.core fit y)) (.wrapper rb),ox,oy⟩
    rw [instructionBound,dif_pos fit,List.length_append,List.length_append,n,d]
    omega
  · obtain ⟨e,n,r,t⟩ := p.entry.begin_pair q.entry pub.sp
    obtain ⟨w,d,ra,rb,ox,oy⟩ := close_pair p.entry q.entry
      (p.entry.reject fit) (q.entry.reject fit) pub.sp
    refine ⟨e ++ w,_,_,?_,.wrapper (r.append ra),.wrapper (t.append rb),ox,oy⟩
    rw [instructionBound,dif_neg fit,List.length_append,n,d]

#print axioms Setup.serial

end Crypto.BlsVerify.X86_64.Stages
