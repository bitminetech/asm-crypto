import Proofs.Secp256k1Verify.Material
import Proofs.Secp256k1Verify.ARMGateTrace

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Sign.ARM64 (storeWords store_public store_effect reduction reduction_public reduction_effect)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open ECDH.ARM64 (Reads)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

structure Grants (base : BitVec 64) (sp : BitVec 64) (d : Request) (m : Arm64.Memory) : Prop where
  data : Material m sp 928 (base + 4688#64) d
  hash : Reads m d.hash
  first : Reads m d.sig
  second : Reads m (d.sig + 32#64)
  table : ∀ i : Nat, i % 8 = 0 → i + 32 ≤ 464 →
    Reads m (base + 4688#64 + BitVec.ofNat 64 i)

theorem Grants.transfer {base sp d m n} (g : Grants base sp d m)
    (k : Stable m n sp 928) : Grants base sp d n := by
  refine ⟨g.data.transfer k,?_,?_,?_,?_⟩
  · intro j
    have h := g.hash j
    rw [k.canRead g.data.hashClear (8 * j.val) 8 (by omega)]
    exact h
  · intro j
    have h := g.first j
    rw [k.canRead g.data.rClear (8 * j.val) 8 (by omega)]
    exact h
  · intro j
    have h := g.second j
    rw [k.canRead g.data.sClear (8 * j.val) 8 (by omega)]
    exact h
  · intro i ai hi j
    have h := g.table i ai hi j
    rw [BitVec.add_assoc (base + 4688#64),← BitVec.ofNat_add] at h ⊢
    rw [k.canRead g.data.tableClear _ 8 (by omega)]
    exact h

structure Station (base : BitVec 64) (d : Request) (s : State) : Prop where
  context : ScalarContext base (s.sp) (s.readReg64 .x26) s
  grants : Grants base (s.sp) d s.mem
  digest : s.readReg64 .x20 = d.hash
  signature : s.readReg64 .x21 = d.sig
  pool : s.readReg64 .x26 = base + 4792#64
  live : s.status = .Running

variable {base d} {s t : State}

theorem Station.step {ev} (h : Station base d s) (reg : Saved s t)
    (k : Stable s.mem t.mem (s.sp) 928)
    (path : LinkedExecution (program base) s ev t) :
    Station base d t := by
  refine ⟨?_,?_,reg.digest.trans h.digest,reg.signature.trans h.signature,reg.pool.trans h.pool,reg.live⟩
  · rw [reg.stack,reg.pool]
    exact h.context.transfer k (h.context.point.mul.window.keep (Sign.ARM64.linked_grants path))
  · rw [reg.stack]
    exact h.grants.transfer k

theorem Station.keep (h : Station base d s) (reg : Saved s t)
    (same : t.mem = s.mem) : Station base d t := by
  have k : Stable s.mem t.mem (s.sp) 928 := by
    rw [same]
    exact Stable.refl _ _ _
  refine ⟨?_,?_,reg.digest.trans h.digest,reg.signature.trans h.signature,reg.pool.trans h.pool,reg.live⟩
  · rw [reg.stack,reg.pool]
    exact h.context.transfer k (by rw [same];exact h.context.point.mul.window)
  · rw [reg.stack,same]
    exact h.grants

theorem Station.ready (h : Station base d s) : Sign.ARM64.Ready s :=
  ⟨h.live,h.context.read_pool,h.context.order_words⟩

end Crypto.Secp256k1.Verify.ARM64
