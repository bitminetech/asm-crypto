import Proofs.BlsFastAggregateVerifyCached.X86AddCall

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

open Crypto.BlsG1Double (pointValue coordinates)
structure Added (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : Cpu) (n i left : Nat) (keys : KeyTable) (c : Cache)
    (p q : G1 Fp) (t : Cpu) : Prop where
  pc : t.rip = base+882#64
  resident : Resident l msg a (n+1) left t
  data : SumState l (stack a) (memory a) keys (updated keys c i) p (memory t)
  result : pointValue (memory t) (temporary (stack a)).base = coordinates (G1.add p q)

theorem Added.value {q : G1 Fp} (r : Added l msg base a n i j keys c point q t) :
    pointValue (memory t) (temporary (stack a)).base = coordinates (G1.add point q) :=
  r.result

#print axioms Added.value

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
