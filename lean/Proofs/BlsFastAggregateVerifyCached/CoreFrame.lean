import Proofs.BlsFastAggregateVerifyCached.Answer

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.Baseline (Address Region)
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsFastAggregateVerify (status required)
open Crypto.BlsCoreVerifyPoint (wire)
open Crypto.BlsG1Double (readPoint coordinates pointValue)
open EthLib.Cryptography.Bls (G1 Fp)
open EthLib.Cryptography.Bls.Signatures (DST)

variable {l : Layout} {k j : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m n o : Arm64.Memory} {keys : KeyTable} {old : Cache}


open Crypto.BlsMillerLoop (Unchanged)
theorem Nested.core_saved (g : Nested k j) (v : Space l k msg dst)
    (e : BlsCoreVerifyPoint.Effect (l.core k) j n o) :
    Unchanged n o k.localFrame := by
  have away : j.full.Disjoint k.localFrame := by
    unfold Stack.full
    rw [g.sp]
    exact Stack.child_local v.room g.depth
  intro p h
  have inside := Stack.local_in v.room p h
  exact e.frame p (fun w => v.work p ⟨inside,v.valid.inside p w⟩)
    (fun x => v.out p ⟨inside,x⟩) (fun x => away p ⟨x,h⟩)

#print axioms Nested.core_saved

end Crypto.BlsFastAggregateVerifyCached
