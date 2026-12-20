import Proofs.BlsCoreVerifyPoint.RISCVSerial
import Proofs.BlsFastAggregateVerifyCached.RISCVCoreBridge
import Proofs.BlsFastAggregateVerifyCached.CoreFrame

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

open Shift
variable {q : G1 Fp}

open Crypto.Baseline (BorrowScope)
variable {sc : BorrowScope}

open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
variable {top : Address} {ctx : Context} {g : Grant l.hash ctx top}

theorem Checking.completed {u : CPU} (v : Space l (stack a) msg dst)
    (fit : l.fits) (z : Checking l msg base a n keys (traversed l (memory a)) point s t)
    (ok : accumulated l (memory a) = some point) (finite : point.isInfinity = false)
    (out : BlsCoreVerifyPoint.RISCV64.Stages.Outcome (l.core (stack a)) t u) :
    Ready l base false a u := by
  have preserved := z.nested.core_saved v out.effect
  have check := out.result
  change BlsCoreVerifyPoint.Result (l.core (stack a))
    (BlsG1Double.readPoint (memory t) (stack a).body)
    (BlsCoreVerifyPoint.wire (l.core (stack a)) (memory t)) (memory u) at check
  rw [z.data.effect.wire_eq v] at check
  have answer := verified_answer v fit z.data.effect z.data.table.slot z.nested out.effect
    ok finite z.data.acc check
  have entered : BlsXmd.RISCV64.Plain s t := ⟨z.entry.r3,z.entry.r4⟩
  refine ⟨out.pc.trans z.entry.link,out.abi.stack.trans (z.entry.stack.trans z.resident.sp),
    ?_,answer,z.resident.fixed.trans (entered.trans out.abi.toPlain)⟩
  intro p hp
  have hit := spill_in v.room p hp
  exact (preserved p hit).trans ((z.saved p hit).trans (z.resident.saved p hp))

#print axioms Checking.completed

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
