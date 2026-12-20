import Proofs.BlsFastAggregateVerifyCached.RISCVAddCall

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

open Crypto.BlsG1Double (pointValue coordinates)
structure Added (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : CPU) (n i left : Nat) (keys : KeyTable) (c : Cache)
    (p q : G1 Fp) (t : CPU) : Prop where
  pc : t.pc = base+362#64
  resident : Resident l msg a (n+1) left t
  data : SumState l (stack a) (memory a) keys (updated keys c i) p (memory t)
  result : pointValue (memory t) (temporary (stack a)).base = coordinates (G1.add p q)

theorem Added.value {q : G1 Fp} (r : Added l msg base a n i j keys c point q t) :
    pointValue (memory t) (temporary (stack a)).base = coordinates (G1.add point q) :=
  r.result

#print axioms Added.value

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
