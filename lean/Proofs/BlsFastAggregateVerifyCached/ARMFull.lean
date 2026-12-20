import Proofs.BlsFastAggregateVerifyCached.ARMCorePlan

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


open Crypto.BlsXmd.ARM64 (Context)
open Crypto.BlsHashToG2Point.ARM64 (Grant)
variable {top : Address} {ctx : Context} {g : l.fits → Grant l.hash ctx top}

inductive Full (base : Address) (g : l.fits → Grant l.hash ctx top)
    (msg : Input l.hash l.msg) (dst : Input l.hash DST) :
    State → List InstructionObservation → State → Prop where
  | outer {s t e} (run : Journey base s e t) : Full base g msg dst s e t
  | core {s t e} (k : Stack) (fit : l.fits)
      (run : BlsCoreVerifyPoint.ARM64.Stages.Journey (l := l.core k) (base + BitVec.ofInt 64 CallSite.core.delta) (g fit) msg dst s e t) : Full base g msg dst s e t
  | append {s t u e f} (first : Full base g msg dst s e t) (next : Full base g msg dst t f u) :
      Full base g msg dst s (e ++ f) u

theorem Full.wrapper {e} (code : LinkedExecution (imageAt base) s e t) : Full base g msg dst s e t :=
  .outer (.wrapper code)

#print axioms Full.wrapper

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
