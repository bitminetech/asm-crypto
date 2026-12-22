import Proofs.Secp256k1Verify.Material
import Proofs.Secp256k1Verify.RISCVGateTrace

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Sign.RISCV64 (scalarWords wordsAt)
open Sign.RISCV64 (storeWords store_public store_effect reduction reduction_public reduction_effect Readable store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

structure Grants (base : BitVec 64) (sp : BitVec 64) (d : Request) (m : Arm64.Memory) : Prop where
  data : Material m sp 992 (base + 6072#64) d
  hash : (∀ i < 32, (Access.read (d.hash + BitVec.ofNat 64 i) .byte).permitted m = true)
  first : (∀ i < 32, (Access.read (d.sig + BitVec.ofNat 64 i) .byte).permitted m = true)
  second : (∀ i < 32, (Access.read ((d.sig + 32#64) + BitVec.ofNat 64 i) .byte).permitted m = true)
  table : ∀ i : Nat, i % 8 = 0 → i + 32 ≤ 464 →
    Readable m (base + 6072#64 + BitVec.ofNat 64 i)

theorem Grants.transfer {base sp d m n} (g : Grants base sp d m)
    (k : Stable m n sp 992) : Grants base sp d n := by
  refine ⟨g.data.transfer k,?_,?_,?_,?_⟩
  · intro j hj
    have h := g.hash j hj
    simp only [Access.permitted,Crypto.RISCV64.Width.bytes] at h ⊢
    rw [k.canRead g.data.hashClear j 1 (by omega)]
    exact h
  · intro j hj
    have h := g.first j hj
    simp only [Access.permitted,Crypto.RISCV64.Width.bytes] at h ⊢
    rw [k.canRead g.data.rClear j 1 (by omega)]
    exact h
  · intro j hj
    have h := g.second j hj
    simp only [Access.permitted,Crypto.RISCV64.Width.bytes] at h ⊢
    rw [k.canRead g.data.sClear j 1 (by omega)]
    exact h
  · intro i ai hi j
    have h := g.table i ai hi j
    simp only [Access.permitted,Crypto.RISCV64.Width.bytes] at h ⊢
    rw [BitVec.add_assoc (base + 6072#64),← BitVec.ofNat_add] at h ⊢
    rw [k.canRead g.data.tableClear _ 8 (by omega)]
    exact h

structure Station (base : BitVec 64) (d : Request) (s : CPU) : Prop where
  context : ScalarContext base (s.reg 2) (s.reg 25) s
  grants : Grants base (s.reg 2) d s.mem
  digest : s.reg 18 = d.hash
  signature : s.reg 19 = d.sig
  pool : s.reg 25 = base + 6176#64

variable {base d} {s t : CPU}

theorem Station.step {ev} (h : Station base d s) (reg : Saved s t)
    (k : Stable s.mem t.mem (s.reg 2) 992)
    (path : Replay (program base) s ev t) :
    Station base d t := by
  refine ⟨?_,?_,reg.digest.trans h.digest,reg.signature.trans h.signature,reg.pool.trans h.pool⟩
  · rw [reg.stack,reg.pool]
    exact h.context.transfer k (linked_window path h.context.point.mul.window)
  · rw [reg.stack]
    exact h.grants.transfer k

theorem Station.keep (h : Station base d s) (reg : Saved s t)
    (same : t.mem = s.mem) : Station base d t := by
  have k : Stable s.mem t.mem (s.reg 2) 992 := by
    rw [same]
    exact Stable.refl _ _ _
  refine ⟨?_,?_,reg.digest.trans h.digest,reg.signature.trans h.signature,reg.pool.trans h.pool⟩
  · rw [reg.stack,reg.pool]
    exact h.context.transfer k (by rw [same];exact h.context.point.mul.window)
  · rw [reg.stack,same]
    exact h.grants

end Crypto.Secp256k1.Verify.RISCV64
