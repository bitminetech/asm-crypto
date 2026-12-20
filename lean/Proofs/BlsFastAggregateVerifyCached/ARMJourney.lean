import Proofs.BlsFastAggregateVerifyCached.ARMNext
import Proofs.BlsFastAggregateVerifyCached.ARMValidate
import Proofs.BlsFastAggregateVerifyCached.ARMAddPair

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Wrapper (hinted)
variable {fast : Bool}

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}

open Crypto.BlsG1Double (onCurve)
open Crypto.BlsCoreVerify.ARM64.Stages (KeySite KeyRun)

structure LoopSite (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (fast : Bool) (a : State) : Prop
    extends RoundAccess l msg dst base a where
  imageAligned : base.toNat % 4 = 0
  validation : ∀ {keys c n i j p s t}, l.table.reads i →
    Validating l msg base fast a n i j keys c p s t → KeySite (validator base) t
  addition : ∀ {keys c n i j p q s t}, l.table.reads i →
    Adding l msg base fast a n i j keys c p q s t → AddImage (adder base) t

inductive Journey (base : Address) : State → List (InstructionObservation) → State → Prop where
  | wrapper {s t e} (path : LinkedExecution (imageAt base) s e t) : Journey base s e t
  | validate {s t e} (path : KeyRun (validator base) s e t) : Journey base s e t
  | add {s t e} (path : BlsG1AddAffine.ARM64.LinkedExecution (adder base) s e t) :
      Journey base s e t
  | append {s t u e f} (first : Journey base s e t) (next : Journey base t f u) :
      Journey base s (e ++ f) u

def walk (l : Layout) (msg : Input l.hash l.msg) (base : Address) (fast : Bool) (a : State)
    (keys : KeyTable) : Walk State (InstructionObservation) where
  path := Journey base
  append := Journey.append
  ready := LoopTop l msg base fast a keys
  done := Finished l msg base fast a keys
  nil := by
    intro s p c done
    cases done with
    | sum _ current _ => exact .wrapper (.nil _ current.live)

variable (h : LoopSite l msg dst base fast a) (r : LoopSite l msg dst base fast b) (same : a.sp = b.sp)
  (g : LoopTop l msg base fast a keys n (i::tail) point c s) (other : LoopTop l msg base fast b keys n (i::tail) point d t)
  (ok : i < l.table.count) (valid : ValidCache l.table.count c) (good : ValidCache l.table.count d)
  (hits : SameHits keys l.table.count (i::tail) c d)
  (curve : onCurve point) (accepted : G1.keyValidatePoint (keys i) = .ok q)

include h r same curve accepted in
theorem Adding.joint {x y : State} (lhs : Adding l msg base fast a n i j keys c point q s t)
    (rhs : Adding l msg base fast b n i j keys d point q x y) (hi : l.table.reads i) :
    ∃ e u f, List.length e ≤ BlsG1AddAffine.ARM64.stepsBound ∧
      Journey base t e u ∧ Journey base y e f ∧
      Added l msg base fast a n i j keys c point q u ∧
      Added l msg base fast b n i j keys d point q f := by
  have left := h.addition hi lhs
  have second := r.addition hi rhs

  obtain ⟨e,u,f,len,m,v,p,w⟩ := add_pair h.entry.inputs hi curve accepted lhs r.entry.inputs rhs same
    h.entry.aligned h.imageAligned left second
  exact ⟨e,u,f,len,.add m,.add v,p,w⟩

#print axioms Adding.joint

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
