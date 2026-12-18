import Proofs.BlsHashToG2Point.Pipeline

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open Crypto.BlsXmd.ARM64 (Same addr addr_add)
open Crypto.BlsFp6Neg (fp2_bytes_agree)
open Crypto.BlsG2Mul (Holds)
open Crypto.BlsG2Double (pointRegion)
open Crypto.Baseline (Address)

variable {l : Layout} {m n : Arm64.Memory} {code : Address} {i : Phase}

theorem Fields.preserve {k : Nat} (v : l.Valid) (h : Fields l m k)
    (same : Same m n l.work) : Fields l n k := by
  have data := h.payload
  have addrEq : addr l.work.base 32 = addr (l.area .buffer).base 24 := by
    change addr l.work.base 32 = addr (addr l.work.base 8) 24
    rw [addr_add]
  refine ⟨?_,?_⟩
  · rw [addrEq] at data ⊢
    exact (same.sub (v.inside .buffer)).bytes (v.area _) data
      (by change 24 + (uniform l.msg l.dst).size ≤ 280; rw [uniform_size])
  · intro j fit
    unfold Layout.lane
    rw [v.lane_same (same.sub (v.inside (.limb j)))]
    exact h.lanes j fit

theorem Phase.Data.preserve (v : l.Valid) (d : i.Data l m)
    (active : 0 < i.remaining) (same : Same m n l.work) : i.Data l n := by
  have sub (b : Block) := same.sub (v.inside b)
  cases i
  · exact Fields.preserve v d same
  · exact Fields.preserve v d same
  · exact Fields.preserve v d same
  · exact Fields.preserve v d same
  · exact Fields.preserve v d same
  · obtain ⟨a,r⟩ := d
    refine ⟨a,r.hit,r.xy.preserve (v.area _) (sub (.xy 0)),?_⟩
    unfold Layout.ready
    rw [fp2_bytes_agree n m (base := l.addr (.u 1)) (v.area _) (sub (.u 1))]
    exact r.ready
  · obtain ⟨a,b,r⟩ := d
    exact ⟨a,b,r.toRoots,r.left.preserve (v.area _) (sub (.xy 0)),
      r.right.preserve (v.area _) (sub (.xy 1))⟩
  · obtain ⟨a,b,r⟩ := d
    exact ⟨a,b,r.toRoots,r.left.preserve (v.area _) (sub (.q 0)),
      r.right.preserve (v.area _) (sub (.xy 1))⟩
  · obtain ⟨a,b,r⟩ := d
    exact ⟨a,b,r.toRoots,r.left.preserve (v.area _) (sub (.q 0)),
      r.right.preserve (v.area _) (sub (.q 1))⟩
  · obtain ⟨a,b,r⟩ := d
    exact ⟨a,b,r.toRoots,r.value.preserve (v.area _) (sub .sum)⟩
  · exact False.elim ((Nat.lt_irrefl 0) active)
  · exact False.elim ((Nat.lt_irrefl 0) active)

theorem Answer.preserve (v : l.Valid) (h : Answer l m code)
    (same : Same m n (pointRegion l.point)) : Answer l n code := by
  refine ⟨h.1,fun ok => ?_⟩
  obtain ⟨value,canonical⟩ := h.2 ok
  have held := canonical.holds.preserve v.point (n := n) same
  exact ⟨held.decode_eq.symm ▸ value,held.canonical⟩

#print axioms Fields.preserve
#print axioms Phase.Data.preserve
#print axioms Answer.preserve

end Crypto.BlsHashToG2Point
