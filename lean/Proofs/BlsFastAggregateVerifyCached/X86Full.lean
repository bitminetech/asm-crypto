import Proofs.BlsFastAggregateVerifyCached.X86CorePlan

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


open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
variable {top : Address} {ctx : Context} {g : l.fits → Grant l.hash ctx top}

inductive Full (base : Address) (auth : Authority) (g : l.fits → Grant l.hash ctx top)
    (msg : Input l.hash l.msg) (dst : Input l.hash DST) :
    Cpu → List Event → Cpu → Prop where
  | outer {s t e} (run : Journey hasADX base auth s e t) : Full base auth g msg dst s e t
  | core {s t e} (k : Stack) (fit : l.fits)
      (entry : BlsCoreVerifyPoint.X86_64.Stages.Entry (l.core k) msg dst
        (CallSite.core.target hasADX base) hasADX auth s)
      (run : BlsCoreVerifyPoint.X86_64.Stages.Journey (l := l.core k) (CallSite.core.target hasADX base) auth (g fit) msg dst s e t) : Full base auth g msg dst s e t
  | append {s t u e f} (first : Full base auth g msg dst s e t) (next : Full base auth g msg dst t f u) :
      Full base auth g msg dst s (e ++ f) u

theorem Full.wrapper {e} (code : Traverse hasADX base auth s e t) : Full base auth g msg dst s e t :=
  .outer (.wrapper code)

#print axioms Full.wrapper

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
