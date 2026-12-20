import Proofs.BlsFastAggregateVerifyCached.X86Next
import Proofs.BlsFastAggregateVerifyCached.X86Validate
import Proofs.BlsFastAggregateVerifyCached.X86StdAddPair
import Proofs.BlsFastAggregateVerifyCached.X86ADXAddPair

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}

open Crypto.BlsG1Double (onCurve)
open Crypto.BlsCoreVerify.X86_64.Stages (KeySite KeyRun)

def additionBound (fast : Bool) : Nat :=
  if fast then BlsG1AddAffine.X86_64.ADX.traceBound else BlsG1AddAffine.X86_64.traceBound

def AdditionSite (fast : Bool) (base : Val) (auth : Authority) (t : Cpu) : Prop :=
  if fast then ADX.AddImage (ADX.adder base) auth t else Std.AddImage (Std.adder base) auth t

def AdditionRun (fast : Bool) (base : Val) (auth : Authority) (s : Cpu) (e : List Event) (t : Cpu) :=
  if fast then LinkedReplay (BlsG1AddAffine.X86_64.ADX.family (ADX.adder base)) auth s e t
  else LinkedReplay (BlsG1AddAffine.X86_64.family (Std.adder base)) auth s e t

structure LoopSite (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (fast : Bool) (auth : Authority) (a : Cpu) : Prop
    extends RoundAccess l msg dst base fast auth a where
  stackABI : (a.regs.get .rsp).toNat % 16 = 8
  validation : ∀ {keys c n i j p s t}, l.table.reads i →
    Validating l msg base fast a n i j keys c p s t → KeySite fast (validator fast base) auth t
  addition : ∀ {keys c n i j p q s t}, l.table.reads i →
    Adding l msg base fast a n i j keys c p q s t → AdditionSite fast base auth t

inductive Journey (fast : Bool) (base : Address) (auth : Authority) : Cpu → List (Event) → Cpu → Prop where
  | wrapper {s t e} (path : Traverse fast base auth s e t) : Journey fast base auth s e t
  | validate {s t e} (path : KeyRun fast (validator fast base) auth s e t) : Journey fast base auth s e t
  | add {s t e} (path : AdditionRun fast base auth s e t) :
      Journey fast base auth s e t

  | move {s t e} (path : ShiftPath fast base auth s e t) : Journey fast base auth s e t
  | append {s t u e f} (first : Journey fast base auth s e t) (next : Journey fast base auth t f u) :
      Journey fast base auth s (e ++ f) u

def walk (l : Layout) (msg : Input l.hash l.msg) (fast : Bool) (base : Address) (auth : Authority) (a : Cpu)
    (keys : KeyTable) : Walk Cpu (Event) where
  path := Journey fast base auth
  append := Journey.append
  ready := LoopTop l msg base a keys
  done := Finished l msg base a keys
  nil := by
    intro s p c done
    exact .wrapper (.wrapper (.nil _))

variable (h : LoopSite l msg dst base fast auth a) (r : LoopSite l msg dst base fast right b) (same : a.regs.get .rsp = b.regs.get .rsp)
  (g : LoopTop l msg base a keys n (i::tail) point c s) (other : LoopTop l msg base b keys n (i::tail) point d t)
  (ok : i < l.table.count) (valid : ValidCache l.table.count c) (good : ValidCache l.table.count d)
  (hits : SameHits keys l.table.count (i::tail) c d)
  (curve : onCurve point) (accepted : G1.keyValidatePoint (keys i) = .ok q)

include h r same curve accepted in
theorem Adding.joint {x y : Cpu} (lhs : Adding l msg base fast a n i j keys c point q s t)
    (rhs : Adding l msg base fast b n i j keys d point q x y) (hi : l.table.reads i) :
    ∃ e u f, List.length e ≤ additionBound fast ∧
      Journey fast base auth t e u ∧ Journey fast base right y e f ∧
      Added l msg base a n i j keys c point q u ∧
      Added l msg base b n i j keys d point q f := by
  have left := h.addition hi lhs
  have second := r.addition hi rhs

  have aligned := h.stackABI
  have ret : canonical (base+882#64) = true := (h.entry.code.code 882 (by cases fast <;> decide +kernel)).1
  cases fast
  · obtain ⟨e,u,f,len,m,v,p,w⟩ := Std.add_pair h.entry.inputs hi curve accepted lhs r.entry.inputs rhs same
      aligned ret left second
    exact ⟨e,u,f,len,.add m,.add v,p,w⟩
  · obtain ⟨e,u,f,len,m,v,p,w⟩ := ADX.add_pair h.entry.inputs hi curve accepted lhs r.entry.inputs rhs same
      aligned ret left second
    exact ⟨e,u,f,len,.add m,.add v,p,w⟩

#print axioms Adding.joint

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
