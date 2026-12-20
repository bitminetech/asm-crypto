import Proofs.BlsFastAggregateVerifyCached.RISCVMiss
import Proofs.BlsFastAggregateVerifyCached.Stored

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

structure Validated (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : CPU) (n i left : Nat) (keys : KeyTable) (c : Cache)
    (p : G1 Fp) (t : CPU) : Prop where
  pc : t.pc = base+274#64
  resident : Resident l msg a (n+1) left t
  entry : t.reg 26#5 = (l.table.slot i).base
  input : t.reg 25#5 = (l.table.input i).base
  status : t.reg 10#5 = BlsKeyValidatePoint.status (keys i)
  data : SumState l (stack a) (memory a) keys c p (memory t)
  result : BlsKeyCacheFill.PointResult (l.table.single i) i (memory t) (temporary (stack a)).base

variable (v : Space l (stack a) msg dst) (hi : l.table.reads i)
  (r : Validated l msg base a n i j keys c point t)

include r v hi in
theorem Validated.stored (miss : ¬(c i).hit (keys i)) :
    SumState l (stack a) (memory a) keys (updated keys c i) point
      (store true l.table i (stack a) (memory t) (BlsKeyValidatePoint.status (keys i))) :=
  r.data.stored v hi miss r.result _

#print axioms Validated.stored

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
