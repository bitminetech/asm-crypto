import Proofs.BlsEthFastAggregateVerify.ARMEmpty
import Proofs.BlsFastVerify.ARMSerial
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : State}




open Crypto.BlsCoreVerify (wire)
open Crypto.BlsXmd.ARM64 (Context)
open Crypto.BlsHashToG2Point.ARM64 (Grant)

structure Same (l : Layout) (a b : State) : Prop where
  sp : a.sp = b.sp
  link : a.readReg64 .lr = b.readReg64 .lr
  key : l.keys.keys (memory a) = l.keys.keys (memory b)
  sig : wire (l.child.core (stack a)) (memory a) = wire (l.child.core (stack b)) (memory b)

variable {top : Address} {ctx : Context} {g : l.verifies → Grant l.child.hash ctx top}

structure Setup (l : Layout) (msg : Input l.child.hash l.msg) (dst : Input l.child.hash DST)
    (base : Address) (g : l.verifies → Grant l.child.hash ctx top) (a : State) : Prop where
  entry : Entry l msg dst base a
  worker : ∀ fit, BlsFastVerify.ARM64.Stages.SiteForAggregate l.child msg dst (coreBase base) (g fit) (launch a)

inductive Journey (base : Address) (g : l.verifies → Grant l.child.hash ctx top)
    (msg : Input l.child.hash l.msg) (dst : Input l.child.hash DST) :
    State → List InstructionObservation → State → Prop where
  | wrapper {s t e} (run : LinkedExecution (imageAt base) s e t) : Journey base g msg dst s e t
  | core {s t e} (fit : l.verifies)
      (run : BlsFastVerify.ARM64.Stages.Journey (coreBase base) (g fit) msg dst s e t) : Journey base g msg dst s e t
  | append {s u t e f} (left : Journey base g msg dst s e u)
      (right : Journey base g msg dst u f t) : Journey base g msg dst s (e ++ f) t

open Classical in
noncomputable def instructionBound (g : l.verifies → Grant l.child.hash ctx top) (a : State) :=
  if fit : l.verifies then BlsFastVerify.ARM64.Stages.instructionBound (g fit) (launch a) + 25
  else if l.fits then 57 else 21

theorem Setup.serial (p : Setup l msg dst base g a) (q : Setup l msg dst base g b)
    (pub : Same l a b) :
    ∃ e u v, List.length e ≤ instructionBound g a ∧
      Journey base g msg dst a e u ∧ Journey base g msg dst b e v ∧
      Outcome l ctx.image.fast a u ∧ Outcome l ctx.image.fast b v := by
  by_cases fit : l.verifies
  · obtain ⟨e,n,r,t⟩ := p.entry.prefix q.entry fit pub.sp
    have left := p.entry.worker_setup fit (p.worker fit)
    have right := q.entry.worker_setup fit (q.worker fit)
    obtain ⟨f,s,u,k,x,y,h,i⟩ := left.serial right (p.entry.worker_same q.entry fit pub.sp pub.key pub.sig)
    obtain ⟨w,d,ra,rb,ox,oy⟩ := close_pair p.entry q.entry (p.entry.accept fit h)
      (q.entry.accept fit i) pub.link pub.sp
    refine ⟨e ++ f ++ w,_,_,?_,.append (.append (.wrapper r) (.core fit x)) (.wrapper ra),
      .append (.append (.wrapper t) (.core fit y)) (.wrapper rb),ox,oy⟩
    rw [instructionBound,dif_pos fit,List.length_append,List.length_append,n,d]
    omega
  · by_cases room : l.fits
    · have zero : l.keys.count = 0 := Classical.byContradiction (fun nz => fit ⟨room,nz⟩)
      obtain ⟨e,n,r,t⟩ := p.entry.empty_pair q.entry room zero pub.sp
      obtain ⟨w,d,ra,rb,ox,oy⟩ := close_pair (fast := ctx.image.fast) p.entry q.entry
        (p.entry.empty_ready room zero) (q.entry.empty_ready room zero) pub.link pub.sp
      refine ⟨e ++ w,_,_,?_,.wrapper (r.append ra),.wrapper (t.append rb),ox,oy⟩
      rw [instructionBound,dif_neg fit,if_pos room,List.length_append,n,d]
    · obtain ⟨e,n,r,t⟩ := p.entry.begin_pair q.entry pub.sp
      obtain ⟨w,d,ra,rb,ox,oy⟩ := close_pair (fast := ctx.image.fast) p.entry q.entry
        (p.entry.reject room) (q.entry.reject room) pub.link pub.sp
      refine ⟨e ++ w,_,_,?_,.wrapper (r.append ra),.wrapper (t.append rb),ox,oy⟩
      rw [instructionBound,dif_neg fit,if_neg room,List.length_append,n,d]

#print axioms Setup.serial

end Crypto.BlsEthFastAggregateVerify.ARM64.Stages
