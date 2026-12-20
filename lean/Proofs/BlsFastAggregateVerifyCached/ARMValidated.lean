import Proofs.BlsFastAggregateVerifyCached.ARMMiss
import Proofs.BlsFastAggregateVerifyCached.Stored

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

structure Validated (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (fast : Bool) (a : State) (n i left : Nat) (keys : KeyTable) (c : Cache)
    (p : G1 Fp) (t : State) : Prop where
  pc : t.pc = base+420#64
  resident : Resident l msg fast a (n+1) left t
  entry : t.readReg64 .x28 = (l.table.slot i).base
  input : t.readReg64 .x27 = (l.table.input i).base
  status : t.readReg64 .x0 = BlsKeyValidatePoint.status (keys i)
  data : SumState l (stack a) (memory a) keys c p (memory t)
  result : BlsKeyCacheFill.PointResult (l.table.single i) i (memory t) (temporary (stack a)).base

variable (v : Space l (stack a) msg dst) (hi : l.table.reads i)
  (r : Validated l msg base fast a n i j keys c point t)

include r v hi in
theorem Validated.stored (miss : ¬(c i).hit (keys i)) :
    SumState l (stack a) (memory a) keys (updated keys c i) point
      (store false l.table i (stack a) (memory t) (BlsKeyValidatePoint.status (keys i))) :=
  r.data.stored v hi miss r.result _

#print axioms Validated.stored

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
