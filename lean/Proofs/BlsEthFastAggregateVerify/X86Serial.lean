import Proofs.BlsEthFastAggregateVerify.X86Empty
import Proofs.BlsFastVerify.X86Serial
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.X86_64.Stages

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
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}




open Crypto.BlsCoreVerify (wire)
open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

structure Same (l : Layout) (a b : Cpu) : Prop where
  sp : a.regs.get .rsp = b.regs.get .rsp
  key : l.keys.keys (memory a) = l.keys.keys (memory b)
  sig : wire (l.child.core (stack a)) (memory a) = wire (l.child.core (stack b)) (memory b)

variable {top : Address} {ctx : Context} {g : l.verifies → Grant l.child.hash ctx top}

structure Setup (l : Layout) (msg : Input l.child.hash l.msg) (dst : Input l.child.hash DST)
    (base : Address) (auth : Authority) (g : l.verifies → Grant l.child.hash ctx top) (a : Cpu) : Prop where
  entry : Entry l msg dst base hasADX auth a
  worker : ∀ fit, BlsFastVerify.X86_64.Stages.SiteForAggregate l.child msg dst (coreBase hasADX base) auth (g fit) (launch hasADX a)

inductive Journey (base : Address) (auth : Authority) (g : l.verifies → Grant l.child.hash ctx top)
    (msg : Input l.child.hash l.msg) (dst : Input l.child.hash DST) :
    Cpu → List Event → Cpu → Prop where
  | wrapper {s t e} (run : LinkedReplay (profileWrapperFamily hasADX base) auth s e t) : Journey base auth g msg dst s e t
  | empty {s t e} (run : LinkedReplay (Empty.family hasADX base) auth s e t) : Journey base auth g msg dst s e t
  | core {s t e} (fit : l.verifies)
      (run : BlsFastVerify.X86_64.Stages.Journey (coreBase hasADX base) auth (g fit) msg dst s e t) : Journey base auth g msg dst s e t
  | append {s u t e f} (left : Journey base auth g msg dst s e u)
      (right : Journey base auth g msg dst u f t) : Journey base auth g msg dst s (e ++ f) t

open Classical in
noncomputable def instructionBound (g : l.verifies → Grant l.child.hash ctx top) (a : Cpu) :=
  if fit : l.verifies then BlsFastVerify.X86_64.Stages.instructionBound (g fit) (launch hasADX a) + 24
  else if l.fits then 44 else 20

theorem Setup.serial (p : Setup l msg dst base auth g a) (q : Setup l msg dst base auth g b)
    (pub : Same l a b) :
    ∃ e u v, List.length e ≤ instructionBound g a ∧
      Journey base auth g msg dst a e u ∧ Journey base auth g msg dst b e v ∧
      Outcome l a u ∧ Outcome l b v := by
  by_cases fit : l.verifies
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
  · by_cases room : l.fits
    · have zero : l.keys.count = 0 := Classical.byContradiction (fun nz => fit ⟨room,nz⟩)
      obtain ⟨e,n,r,t⟩ := p.entry.screen_pair q.entry room pub.sp
      obtain ⟨f,len,x,y⟩ := p.entry.empty_pair q.entry room zero pub.sig
      obtain ⟨w,d,ra,rb,ox,oy⟩ := close_pair p.entry q.entry
        (p.entry.empty_ready room zero) (q.entry.empty_ready room zero) pub.sp
      refine ⟨e ++ f ++ w,_,_,?_,.append (.append (.wrapper r) (.empty x)) (.wrapper ra),
        .append (.append (.wrapper t) (.empty y)) (.wrapper rb),ox,oy⟩
      rw [instructionBound,dif_neg fit,if_pos room,List.length_append,List.length_append,n,d]
      omega
    · obtain ⟨e,n,r,t⟩ := p.entry.begin_pair q.entry pub.sp
      obtain ⟨w,d,ra,rb,ox,oy⟩ := close_pair p.entry q.entry
        (p.entry.reject room) (q.entry.reject room) pub.sp
      refine ⟨e ++ w,_,_,?_,.wrapper (r.append ra),.wrapper (t.append rb),ox,oy⟩
      rw [instructionBound,dif_neg fit,if_neg room,List.length_append,n,d]

#print axioms Setup.serial

end Crypto.BlsEthFastAggregateVerify.X86_64.Stages
