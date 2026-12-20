import Proofs.BlsFastAggregateVerifyCached.ARMAddCall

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

open Crypto.BlsG1Double (pointValue coordinates)
structure Added (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (fast : Bool) (a : State) (n i left : Nat) (keys : KeyTable) (c : Cache)
    (p q : G1 Fp) (t : State) : Prop where
  pc : t.pc = base+552#64
  resident : Resident l msg fast a (n+1) left t
  data : SumState l (stack a) (memory a) keys (updated keys c i) p (memory t)
  result : pointValue (memory t) (temporary (stack a)).base = coordinates (G1.add p q)

theorem Added.value {q : G1 Fp} (r : Added l msg base fast a n i j keys c point q t) :
    pointValue (memory t) (temporary (stack a)).base = coordinates (G1.add point q) :=
  r.result

#print axioms Added.value

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
