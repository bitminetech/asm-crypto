import Proofs.BlsFastAggregateVerifyCached.SumState
import Proofs.BlsAggregateKeys.Preservation

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.Baseline (Address)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.BlsHashToG2Point (Retained Input)
open Crypto.BlsG1Double (pointValue pointRegion)
open Crypto.HMACSHA256 (regionSlice_valid)
open EthLib.Cryptography.Bls.Signatures (DST)
open EthLib.Cryptography.Bls (G1 Fp)

variable {l : Layout} {k : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m u n : Arm64.Memory} {keys : KeyTable} {old : Cache} {p : G1 Fp}

structure Pushed (k : Stack) (m n : Arm64.Memory) : Prop where
  access : Retained m n
  outside : ∀ p, ¬k.returnSlot.Contains p → n.cells p = m.cells p

theorem Pushed.frame (r : Pushed k m n) (h : k.fits) : Frame k m n :=
  ⟨r.access,fun p away => r.outside p (fun yes => away (Stack.link_in h p yes))⟩

theorem Pushed.localFrame (r : Pushed k m n) (h : k.fits) : Unchanged m n k.localFrame :=
  fun p hit => r.outside p (fun yes => Stack.link_local h p ⟨yes,hit⟩)

theorem Space.acc (v : Space l k msg dst) : (pointRegion k.body).Valid := by
  have h := v.local_valid
  change k.body.toNat + k.own ≤ 2^64 at h
  have z := v.localRoom
  change k.body.toNat + 144 ≤ 2^64
  omega

theorem Pushed.preserve (r : Pushed k u n) (v : Space l k msg dst)
    (d : SumState l k m keys old p u) : SumState l k m keys old p n := by
  have f := r.frame v.room
  refine ⟨?_,f.preserved v d.table,(f.output v).trans d.zero,d.effect.trans (f.effect l)⟩
  exact (BlsAggregateKeys.point_agrees _ _ _ v.acc
    (fun x hit => r.localFrame v.room x (v.point_in x hit))).trans d.acc

#print axioms Pushed.frame
#print axioms Pushed.localFrame
#print axioms Space.acc
#print axioms Pushed.preserve

end Crypto.BlsFastAggregateVerifyCached
