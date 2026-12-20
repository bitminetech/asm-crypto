import Proofs.BlsG1Double.ARMReturn
import Proofs.BlsFastAggregateVerifyCached.ARMMiss
import Proofs.BlsFastAggregateVerifyCached.Upper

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

open Crypto.BlsCoreVerify.ARM64.Stages (Fixed)
open Crypto.BlsG1Double.ARM64 (ReturnFacts)
open Crypto.HMACSHA256 (stackRegion)

variable {site : CallSite} {u : State}

theorem Resident.child (v : Space l (stack a) msg dst)
    (r : Resident l msg fast a n j s) (e : Entered site base s t)
    (back : ReturnFacts t u) (fixed : Fixed fast t u)
    (saved : Unchanged (memory s) (memory t) (stack a).localFrame)
    (c : Child (stack a) (memory t) (memory u)) : Resident l msg fast a n j u := by
  have keep := c.saved v saved (off := 288) (len := 96) (by decide) rfl
  have z := r.regs
  have launch : Fixed fast s t :=
    ⟨e.r18,BlsXmd.ARM64.vector_registers e.vectors,fun _ => e.vectors,e.fpsr,e.tp⟩
  refine ⟨?_,back.stack.trans (e.stack.trans r.sp),
    fun p h => (keep p h).trans (r.saved p h),back.live,r.fixed.trans (launch.trans fixed)⟩
  exact ⟨(back.saved 2).trans (e.r19.trans z.key),
    (back.saved 3).trans (e.r20.trans z.cursor),
    (back.saved 4).trans (e.r21.trans z.cache),
    (back.saved 5).trans (e.r22.trans z.message),
    (back.saved 6).trans (e.r23.trans z.signature),
    (back.saved 7).trans (e.r24.trans z.work),
    (back.saved 8).trans (e.r25.trans z.output),
    (back.saved 9).trans (e.r26.trans z.remaining)⟩

#print axioms Resident.child

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
