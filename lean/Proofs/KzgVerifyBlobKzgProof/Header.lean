import Proofs.KzgVerifyBlobKzgProof.Frame

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProof

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsMillerLoop (Stack)

theorem Effect.capacity {l : Layout} {v : Input} {k : Stack} {m n : Arm64.Memory}
    (h : Effect l v k m n) (s : Space l v k) (c : Contents l v m) :
    (n.read64 l.work).toNat = v.capacity := by
  have same : n.read64 l.work = m.read64 l.work :=
    read64_eq_of_cells _ fun i => h.header _ (caller_region_contains_offset _ s.valid.header_valid i.val i.isLt)
  rw [same,c.size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt s.valid.capacity]

theorem Effect.refl (l : Layout) (v : Input) (k : Stack) (m : Arm64.Memory) :
    Effect l v k m m := (Trail.refl l v k m).toEffect

#print axioms Effect.capacity
#print axioms Effect.refl

end Crypto.Kzg.VerifyBlobKzgProof
