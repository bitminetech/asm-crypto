import Proofs.BlsFastVerify.X86Encode
import Proofs.BlsFastVerify.X86Close
import Proofs.BlsCoreVerify.X86Serial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open X86
open Crypto.X86_64 (byteView)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : Cpu} {base : Val} {k : Stack} {fast : Bool}

open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Authority)
variable {auth right : Authority}

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start dispatch

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

open Crypto.BlsCoreVerify (wire)
open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
variable {top : Address} {ctx : Context} {g : Grant l.hash ctx top}

structure Same (l : Layout) (a b : Cpu) : Prop where
  sp : a.regs.get .rsp = b.regs.get .rsp
  keys : l.keys.keys (memory a) = l.keys.keys (memory b)
  sig : wire (l.core (stack a)) (memory a) = wire (l.core (stack b)) (memory b)

omit [FeatureProfile] in
theorem Same.stack_eq (h : Same l a b) : stack a = stack b := by unfold stack;rw [h.sp]

structure Setup (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (auth : Authority) (g : Grant l.hash ctx top) (a : Cpu) : Prop where
  entry : Entry l msg dst base hasADX auth a
  sum : SumSite base hasADX auth (launch hasADX a)
  encode : ∀ {s}, Landing l msg (stack a) hasADX base .compress s →
    Effect l (stack a) (memory a) (memory s) → EncodeSite base hasADX auth s
  worker : ∀ {s}, Landing l msg (stack a) hasADX base .core s →
    Effect l (stack a) (memory a) (memory s) →
    BlsCoreVerify.X86_64.Stages.SiteForVerify (l.core (stack a)) msg dst (coreBase hasADX base) auth g s

inductive Journey (base : Address) (auth : Authority) (g : Grant l.hash ctx top)
    (msg : Input l.hash l.msg) (dst : Input l.hash DST) :
    Cpu → List Event → Cpu → Prop where
  | wrapper {s t e} (run : LinkedReplay (profileWrapperFamily hasADX base) auth s e t) : Journey base auth g msg dst s e t
  | aggregate {s t e} (run : SumTrace base hasADX auth s e t) : Journey base auth g msg dst s e t
  | encode {s t e} (site : EncodeSite base hasADX auth s)
      (run : EncodeTrace base hasADX auth s e t) : Journey base auth g msg dst s e t
  | core {s t e} (k : Stack) (entry : BlsCoreVerify.X86_64.Stages.Entry (l.core k) msg dst (coreBase hasADX base) hasADX auth s)
      (run : BlsCoreVerify.X86_64.Stages.Journey (l := l.core k) (coreBase hasADX base) auth g msg dst s e t) :
      Journey base auth g msg dst s e t
  | append {s u t e f} (left : Journey base auth g msg dst s e u)
      (right : Journey base auth g msg dst u f t) : Journey base auth g msg dst s (e ++ f) t

noncomputable def instructionBound (g : Grant l.hash ctx top) (a : Cpu) :=
  BlsAggregateKeys.X86_64.instructionBound hasADX (launch hasADX a) + encodeLimit hasADX +
    BlsCoreVerify.X86_64.Stages.instructionBound (l := l.core (stack a)) g + 42

#print axioms Same.stack_eq

end Crypto.BlsFastVerify.X86_64.Stages
