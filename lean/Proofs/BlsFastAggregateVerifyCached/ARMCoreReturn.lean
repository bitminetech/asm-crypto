import Proofs.BlsCoreVerifyPoint.ARMSerial
import Proofs.BlsFastAggregateVerifyCached.ARMCoreBridge
import Proofs.BlsFastAggregateVerifyCached.CoreFrame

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
variable {top : Address} {ctx : Context} {g : Grant l.hash ctx top}

theorem Checking.completed {u : State} (v : Space l (stack a) msg dst)
    (fit : l.fits) (z : Checking l msg base ctx.image.fast a n keys (traversed l (memory a)) point s t)
    (ok : accumulated l (memory a) = some point) (finite : point.isInfinity = false)
    (out : BlsCoreVerifyPoint.ARM64.Stages.Outcome (l.core (stack a)) ctx.image.fast t u) :
    Ready l base ctx.image.fast false a u := by
  have preserved := z.nested.core_saved v out.effect
  have check := out.result
  change BlsCoreVerifyPoint.Result (l.core (stack a))
    (BlsG1Double.readPoint (memory t) (stack a).body)
    (BlsCoreVerifyPoint.wire (l.core (stack a)) (memory t)) (memory u) at check
  rw [z.data.effect.wire_eq v] at check
  have answer := verified_answer v fit z.data.effect z.data.table.slot z.nested out.effect
    ok finite z.data.acc check
  have entered : BlsCoreVerify.ARM64.Stages.Fixed ctx.image.fast s t :=
    ⟨z.entry.r18,BlsXmd.ARM64.vector_registers z.entry.vectors,fun _ => z.entry.vectors,z.entry.fpsr,z.entry.tp⟩
  have fixed : BlsCoreVerify.ARM64.Stages.Fixed ctx.image.fast t u :=
    ⟨congrFun out.abi.nonvolatile 0,out.abi.vectors,out.abi.scalar,out.abi.fpsr,out.abi.threadPointer⟩
  refine ⟨out.pc.trans z.entry.link,out.abi.stack.trans (z.entry.stack.trans z.resident.sp),
    ?_,answer,out.live,z.resident.fixed.trans (entered.trans fixed)⟩
  intro p hp
  have hit := spill_in v.room p hp
  exact (preserved p hit).trans ((z.saved p hit).trans (z.resident.saved p hp))

#print axioms Checking.completed

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
