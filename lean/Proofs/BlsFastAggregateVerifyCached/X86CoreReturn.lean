import Proofs.BlsCoreVerifyPoint.X86Serial
import Proofs.BlsFastAggregateVerifyCached.X86CoreBridge
import Proofs.BlsFastAggregateVerifyCached.CoreFrame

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
variable {top : Address} {ctx : Context} {g : Grant l.hash ctx top}

theorem Checking.completed {u : Cpu} (v : Space l (stack a) msg dst)
    (fit : l.fits) (z : Checking l msg base hasADX a n keys (traversed l (memory a)) point s t)
    (ok : accumulated l (memory a) = some point) (finite : point.isInfinity = false)
    (out : BlsCoreVerifyPoint.X86_64.Stages.Outcome (l.core (stack a)) t u) :
    Ready l base false a u := by
  have preserved := z.nested.core_saved v out.effect
  have check := out.result
  change BlsCoreVerifyPoint.Result (l.core (stack a))
    (BlsG1Double.readPoint (memory t) (stack a).body)
    (BlsCoreVerifyPoint.wire (l.core (stack a)) (memory t)) (memory u) at check
  rw [z.data.effect.wire_eq v] at check
  have answer := verified_answer v fit z.data.effect z.data.table.slot z.nested out.effect
    ok finite z.data.acc check
  have sp := out.abi.stack
  rw [z.entry.stack,BitVec.sub_add_cancel,z.resident.sp] at sp
  refine ⟨out.abi.pc.trans (entered_link z.entry),sp,?_,answer,out.abi.live⟩
  intro p hp
  have hit := spill_in v.room p hp
  exact (preserved p hit).trans ((z.saved p hit).trans (z.resident.saved p hp))

#print axioms Checking.completed

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
