import Proofs.BlsFastAggregateVerifyCached.X86Miss
import Proofs.BlsFastAggregateVerifyCached.Stored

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

structure Validated (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : Cpu) (n i left : Nat) (keys : KeyTable) (c : Cache)
    (p : G1 Fp) (t : Cpu) : Prop where
  pc : t.rip = base+557#64
  resident : Resident l msg a (n+1) left t
  entry : t.regs.get .r15 = (l.table.slot i).base
  input : t.regs.get .r14 = (l.table.input i).base
  status : t.regs.get .rax = BlsKeyValidatePoint.status (keys i)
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

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
