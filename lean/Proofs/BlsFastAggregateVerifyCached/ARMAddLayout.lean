import Proofs.BlsG1AddAffine.ARMAmbient
import Proofs.BlsFastAggregateVerifyCached.ARMAddCall
import Proofs.BlsFastAggregateVerifyCached.Addition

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

open Crypto.BlsG1Double (pointRegion onCurve)
open Crypto.BlsAggregateKeys (Operands exact_point)
open Crypto.BlsG1AddAffine (inputRegion)
open Crypto.BlsG1AddAffine.ARM64 (layout stackRegion)
open Crypto.BlsG1AddAffine.ARM64.Ambient (Call)
variable {q : G1 Fp} (v : Space l (stack a) msg dst) (hi : l.table.reads i)
  (curve : onCurve point) (ok : G1.keyValidatePoint (keys i) = .ok q)
  (z : Adding l msg base fast a n i j keys c point q s t)

include z v hi in
theorem add_layout :
    AddLayout l (stack a) i (layout t) (stackRegion t) :=
  v.add_layout hi z.first z.second z.output (len := 1328) (by change 1328 ≤ 3968;decide)
    (by rw [stackRegion,z.childStack];rfl)

include z curve ok in
theorem add_operands : Operands (layout t) (memory t) point (keys i) q :=
  operands curve ok z.acc z.xbytes z.ybytes

#print axioms add_layout
#print axioms add_operands

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
