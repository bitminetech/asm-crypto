import Proofs.BlsG1AddAffine.RISCVAmbient
import Proofs.BlsFastAggregateVerifyCached.RISCVAddCall
import Proofs.BlsFastAggregateVerifyCached.Addition

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Crypto.BlsG1Double (pointRegion onCurve)
open Crypto.BlsAggregateKeys (Operands exact_point)
open Crypto.BlsG1AddAffine (inputRegion)
open Crypto.BlsG1AddAffine.RISCV64 (layout stackRegion)
open Crypto.BlsG1AddAffine.RISCV64.Ambient (Call)
variable {q : G1 Fp} (v : Space l (stack a) msg dst) (hi : l.table.reads i)
  (curve : onCurve point) (ok : G1.keyValidatePoint (keys i) = .ok q)
  (z : Adding l msg base a n i j keys c point q s t)

include z v hi in
theorem add_layout :
    AddLayout l (stack a) i (layout t) (stackRegion t) :=
  v.add_layout hi z.first z.second z.output (len := 1408) (by change 1408 ≤ 4080;decide)
    (by rw [stackRegion,show t.reg 2 = _ from z.childStack];rfl)

include z curve ok in
theorem add_operands : Operands (layout t) (memory t) point (keys i) q :=
  operands curve ok z.acc z.xbytes z.ybytes

#print axioms add_layout
#print axioms add_operands

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
