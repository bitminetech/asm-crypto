import Proofs.BlsFastVerify.ARMEncode
import Proofs.BlsFastVerify.ARMClose
import Proofs.BlsCoreVerify.ARMSerial
import Proofs.BlsFastVerify.ARMPlatform
import Proofs.BlsAggregateKeys.ARMPlatform

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Arm64 (State)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start dispatch

open Crypto.BlsCoreVerify (wire)
open Crypto.BlsXmd.ARM64 (Context)
open Crypto.BlsHashToG2Point.ARM64 (Grant)
variable {top : Address} {ctx : Context} {g : Grant l.hash ctx top}

structure Same (l : Layout) (a b : State) : Prop where
  sp : a.sp = b.sp
  link : a.readReg64 .lr = b.readReg64 .lr
  keys : l.keys.keys (memory a) = l.keys.keys (memory b)
  sig : wire (l.core (stack a)) (memory a) = wire (l.core (stack b)) (memory b)

theorem Same.stack_eq (h : Same l a b) : stack a = stack b := by unfold stack;rw [h.sp]

structure Setup (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (g : Grant l.hash ctx top) (a : State) : Prop where
  entry : Entry l msg dst base a
  sum : SumSite base (launch a)
  encode : ∀ {s}, Landing l msg (stack a) base .compress s →
    Effect l (stack a) (memory a) (memory s) → EncodeSite base s
  worker : ∀ {s}, Landing l msg (stack a) base .core s →
    Effect l (stack a) (memory a) (memory s) →
    BlsCoreVerify.ARM64.Stages.SiteForVerify (l.core (stack a)) msg dst (coreBase base) g s

inductive Journey (base : Address) (g : Grant l.hash ctx top)
    (msg : Input l.hash l.msg) (dst : Input l.hash DST) :
    State → List InstructionObservation → State → Prop where
  | wrapper {s t e} (run : LinkedExecution (imageAt base) s e t) : Journey base g msg dst s e t
  | aggregate {s t e} (run : SumTrace base s e t) : Journey base g msg dst s e t
  | encode {s t e} (run : EncodeTrace base s e t) : Journey base g msg dst s e t
  | core {s t e} (k : Stack) (run : BlsCoreVerify.ARM64.Stages.Journey (l := l.core k) (coreBase base) g msg dst s e t) :
      Journey base g msg dst s e t
  | append {s u t e f} (left : Journey base g msg dst s e u)
      (right : Journey base g msg dst u f t) : Journey base g msg dst s (e ++ f) t

noncomputable def instructionBound (g : Grant l.hash ctx top) (a : State) :=
  BlsAggregateKeys.ARM64.instructionBound (launch a) + encodeLimit +
    BlsCoreVerify.ARM64.Stages.instructionBound (l := l.core (stack a)) g + 42

open Crypto.BlsCoreVerify.ARM64.Stages (Fixed)

theorem Journey.fixed {e} (h : Journey base g msg dst s e t) : Fixed ctx.image.fast s t := by
  induction h with
  | wrapper r => exact Fixed.of_full (wrapper_platform r)
  | aggregate r => exact Fixed.of_full (BlsAggregateKeys.ARM64.path_platform r)
  | encode r => exact Fixed.of_full r.platform
  | core _ r => exact r.fixed
  | append _ _ x y => exact x.trans y

#print axioms Same.stack_eq
#print axioms Journey.fixed

end Crypto.BlsFastVerify.ARM64.Stages
