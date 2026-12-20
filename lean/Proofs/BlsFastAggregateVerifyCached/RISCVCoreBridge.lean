import Proofs.BlsAggregateKeys.Operands
import Proofs.BlsFastAggregateVerifyCached.RISCVCoreResources
import Proofs.BlsFastAggregateVerifyCached.RISCVCoreCall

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
variable (z : Checking l msg base a n keys c point s t)
  (v : Space l (stack a) msg dst)

include z in
theorem Checking.nested : Nested (stack a) (BlsCoreVerifyPoint.RISCV64.Stages.stack t) :=
  ⟨z.childStack,(point_depth a t).symm.le⟩

include z v in
theorem Checking.core_setup (fit : l.fits) (data : Contents l msg dst (memory a))
    (site : BlsCoreVerifyPoint.RISCV64.Stages.CachedResources (l.core (stack a)) msg dst (base + BitVec.ofInt 64 CallSite.core.delta) sc g t) :
    BlsCoreVerifyPoint.RISCV64.Stages.Setup (l.core (stack a)) msg dst (base + BitVec.ofInt 64 CallSite.core.delta) sc g t := by
  have e := z.data.effect
  refine site.setup (v.arguments fit z.nested)
    ⟨msg.keep data.message (e.stable v v.message),dst.keep data.tag (e.stable v v.tag)⟩
    ⟨z.entry.pc,z.first,z.second,z.third,z.fourth,z.fifth⟩ ?_
  change BlsG1Neg.Valid (BlsG1Double.readPoint (memory t) (stack a).body)
  rw [BlsAggregateKeys.exact_point z.data.acc]
  exact BlsG1Decode.canonical point

include z v in
theorem Checking.core_same {x y : CPU} {m : Nat}
    (w : Space l (stack b) msg dst) (other : Checking l msg base b m keys d point x y)
    (same : a.reg 2#5 = b.reg 2#5)
    (sig : BlsCoreVerifyPoint.wire (l.core (stack a)) (memory a) =
      BlsCoreVerifyPoint.wire (l.core (stack b)) (memory b)) :
    BlsCoreVerifyPoint.RISCV64.Stages.Same (l.core (stack a)) t y := by
  have st : stack a = stack b := by unfold stack;rw [same]
  refine ⟨z.childStack.trans ((congrArg Stack.child st).trans other.childStack.symm),
    ?_,?_⟩
  · change BlsG1Double.readPoint (memory t) (stack a).body =
      BlsG1Double.readPoint (memory y) (stack a).body
    rw [BlsAggregateKeys.exact_point z.data.acc,st,BlsAggregateKeys.exact_point other.data.acc]
  · change BlsCoreVerifyPoint.wire (l.core (stack a)) (memory t) =
      BlsCoreVerifyPoint.wire (l.core (stack a)) (memory y)
    rw [z.data.effect.wire_eq v,sig,st,other.data.effect.wire_eq w]

#print axioms Checking.nested
#print axioms Checking.core_setup
#print axioms Checking.core_same

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
