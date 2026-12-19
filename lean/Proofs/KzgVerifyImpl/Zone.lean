import Proofs.KzgVerifyImpl.Initial

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Within Stack Unchanged)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

def Layout.zone (l : Layout) : Region := ⟨l.pairs,5480⟩

variable {l : Layout} {k : Stack} {m n : Arm64.Memory} {r : Region}

theorem Layout.Valid.zone (v : l.Valid) : l.zone.Valid :=
  regionSlice_valid _ 384 5480 v.state (by change _ ≤ 5864; decide)

theorem Layout.Valid.zone_in (v : l.Valid) : Within l.zone l.state :=
  regionSlice_inside _ 384 5480 v.state (by change _ ≤ 5864; decide)

theorem Layout.Valid.proof_far (v : l.Valid) :
    l.zone.Disjoint ⟨l.proof,144⟩ := by
  have sep := regionSlices_disjoint _ 144 144 384 5480 v.state (by decide) (by change _ ≤ 5864; decide)
  exact fun p hit => sep p ⟨hit.2,hit.1⟩

structure Constant (l : Layout) (k : Stack) (r : Region) : Prop where
  valid : r.Valid
  stack : k.full.Disjoint r
  work : l.state.Disjoint r
  out : l.out.Disjoint r

theorem Constant.keep (h : Constant l k r) (e : Effect l k m n) : Unchanged m n r :=
  e.unchanged h.stack h.work h.out

theorem Trail.local_write (s : Space l k) (access : Retained m n)
    (f : ∀ p, ¬l.zone.Contains p → n.cells p = m.cells p) : Trail l k m n :=
  ⟨⟨access,fun p h _ _ => f p (fun x => h (s.layout.zone_in p x))⟩,
   fun p h => f p (fun x => s.state p ⟨Stack.local_in s.room p h,s.layout.zone_in p x⟩)⟩

#print axioms Layout.Valid.zone
#print axioms Layout.Valid.zone_in
#print axioms Layout.Valid.proof_far
#print axioms Constant.keep
#print axioms Trail.local_write

end Crypto.Kzg.VerifyImpl
