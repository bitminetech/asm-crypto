import Proofs.Secp256k1Sign.Pack
import Proofs.KzgFrFromDigest.Encoding

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.Kzg.FrFromDigest (digestAt digestValue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxHeartbeats 1600000

structure SeedScalars (m n : Memory) (sp : BitVec 64) (d e : Nat) : Prop where
  secret : (readLimbs n (sp + 424#64)).value = d
  digest : (readLimbs n (sp + 456#64)).value = e
  outside : ∀ q, 64 ≤ (q - (sp + 424#64)).toNat → n.cells q = m.cells q
  permissions : n.perm = m.perm

theorem seed_scalars {m t n sp d e}
    (key : Stored m t (sp + 424#64) d) (hash : Stored t n (sp + 456#64) e) :
    SeedScalars m n sp d e := by
  refine ⟨?_,hash.value,?_,hash.permissions.trans key.permissions⟩
  · have eq : readLimbs n (sp + 424#64) = readLimbs t (sp + 424#64) := by
      apply same_limbs
      intro i
      apply hash.outside
      have := i.isLt
      bv_omega
    rw [eq,key.value]
  · intro q h
    rw [hash.outside q (by bv_omega),key.outside q (by omega)]

theorem digest_kept {m n : Memory} {p : BitVec 64}
    (same : ∀ i : Fin 32, n.cells (p + BitVec.ofNat 64 i.val) =
      m.cells (p + BitVec.ofNat 64 i.val)) :
    digestAt n p = digestAt m p := by
  have eq : AES128GHASH.RV64.octets n p 32 = AES128GHASH.RV64.octets m p 32 := by
    unfold AES128GHASH.RV64.octets
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    unfold Memory.read8
    rw [same ⟨i,List.mem_range.mp hi⟩]
  apply Vector.ext
  intro i hi
  simp only [digestAt,eq]

theorem Stored.digest {m n p d} (h : Stored m n p d) (q : BitVec 64)
    (apart : ∀ i : Fin 32, 32 ≤ (q + BitVec.ofNat 64 i.val - p).toNat) :
    digestAt n q = digestAt m q :=
  digest_kept (fun i => h.outside _ (apart i))

end Crypto.Secp256k1.Sign
