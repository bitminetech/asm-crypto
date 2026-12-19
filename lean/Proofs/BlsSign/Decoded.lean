import Proofs.BlsSign.Scalar

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsSign

open Crypto.Baseline (Region Address)
open Crypto.BlsSecretKey (KeyBytes)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlices_disjoint)
open Crypto.BlsHashToG2Point (savedAt XmdSpace)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.BlsXmd.ARM64 (Same)
open EthLib.Base.ByteOrder (ofLE)

structure Decoded (l : Layout) (top : Address) (depth spill locals : Nat)
    (m saved n : Arm64.Memory) : Prop where
  frame : Frame top depth m n
  preserved : Same saved n (stackRegion top spill)
  scalar : ∀ k, BlsSecretKey.reference (digestAt m l.key) = some k →
    (readLimbs n (savedAt top (spill+locals))).value = ofLE k

variable {l : Layout} {top : Address} {depth spill locals : Nat} {m saved n o : Arm64.Memory}

theorem decode_frame (v : Space l top depth) (lo : 32 ≤ locals) (hi : spill+locals ≤ depth)
    (h : Frame top depth m n) (kept : Same saved n (stackRegion top spill))
    (written : o = BlsSkToPk.parsed n l.key (savedAt top (spill+locals))) :
    Decoded l top depth spill locals m saved o := by
  subst o
  refine ⟨h.parse v (by omega) hi,kept.trans ?_,?_⟩
  · intro q hit
    apply parsed_outside (v.scalar_valid (by omega) hi)
    intro low
    have slices := regionSlices_disjoint _ 0 32 locals spill (v.smaller hi) lo
      (by change locals + spill ≤ spill + locals; omega)
    rw [XmdSpace.upper] at slices
    apply slices q
    refine ⟨?_,hit⟩
    change (⟨savedAt top (spill + locals) + 0#64,32⟩ : Region).Contains q
    rw [BitVec.add_zero]
    exact low
  · intro k valid
    apply scalar_result
    rwa [h.key_kept v]

theorem Decoded.retain (v : Space l top depth) (lo : 32 ≤ locals) (hi : spill+locals ≤ depth)
    (d : Decoded l top depth spill locals m saved n)
    (same : Same n o (stackRegion top (spill+locals))) (k : KeyBytes)
    (valid : BlsSecretKey.reference (digestAt m l.key) = some k) :
    (readLimbs o (savedAt top (spill+locals))).value = ofLE k := by
  rw [scalar_kept v (by omega) hi same,d.scalar k valid]

#print axioms decode_frame
#print axioms Decoded.retain

end Crypto.BlsSign
