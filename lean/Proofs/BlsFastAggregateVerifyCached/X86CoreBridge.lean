import Proofs.BlsAggregateKeys.Operands
import Proofs.BlsFastAggregateVerifyCached.X86CoreResources
import Proofs.BlsFastAggregateVerifyCached.X86CoreCall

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
variable (z : Checking l msg base hasADX a n keys c point s t)
  (v : Space l (stack a) msg dst)

include z in
theorem Checking.nested : Nested (stack a) (BlsCoreVerifyPoint.X86_64.Stages.stack t) :=
  ⟨z.childStack,(point_depth a t).symm.le⟩

include z v in
theorem Checking.core_setup (fit : l.fits) (data : Contents l msg dst (memory a))
    (site : BlsCoreVerifyPoint.X86_64.Stages.CachedResources (l.core (stack a)) msg dst (CallSite.core.target hasADX base) auth g t) :
    BlsCoreVerifyPoint.X86_64.Stages.Setup (l.core (stack a)) msg dst (CallSite.core.target hasADX base) auth g t := by
  have e := z.data.effect
  refine site.setup (v.arguments fit z.nested)
    ⟨msg.keep data.message (e.stable v v.message),dst.keep data.tag (e.stable v v.tag)⟩
    ⟨z.entry.pc,z.first,z.second,z.third,z.fourth,z.fifth,z.entry.live⟩ ?_
  change BlsG1Neg.Valid (BlsG1Double.readPoint (memory t) (stack a).body)
  rw [BlsAggregateKeys.exact_point z.data.acc]
  exact BlsG1Decode.canonical point

include z v in
theorem Checking.core_same {x y : Cpu} {m : Nat}
    (w : Space l (stack b) msg dst) (other : Checking l msg base hasADX b m keys d point x y)
    (same : a.regs.get .rsp = b.regs.get .rsp)
    (sig : BlsCoreVerifyPoint.wire (l.core (stack a)) (memory a) =
      BlsCoreVerifyPoint.wire (l.core (stack b)) (memory b)) :
    BlsCoreVerifyPoint.X86_64.Stages.Same (l.core (stack a)) t y := by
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

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
