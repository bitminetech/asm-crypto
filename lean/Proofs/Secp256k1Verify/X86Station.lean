import Proofs.Secp256k1Verify.Material
import Proofs.Secp256k1Verify.X86GateTrace

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Sign.X86_64 (storeWords store_public store_effect reduction reduction_public reduction_effect Allowed store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

structure Grants (base : BitVec 64) (a : Authority) (sp : BitVec 64) (d : Request) (m : Arm64.Memory) : Prop where
  data : Material m sp 920 (base + 6088#64) d
  hash : Allowed a false d.hash
  first : Allowed a false d.sig
  second : Allowed a false (d.sig + 32#64)
  table : ∀ i : Nat, i % 8 = 0 → i + 32 ≤ 464 →
    Allowed a false (base + 6088#64 + BitVec.ofNat 64 i)
  target : canonical (base + 1107#64) = true

theorem Grants.transfer {base a sp d m n} (g : Grants base a sp d m)
    (k : Stable m n sp 920) : Grants base a sp d n := by
  exact ⟨g.data.transfer k,g.hash,g.first,g.second,g.table,g.target⟩

structure Station (base : BitVec 64) (a : Authority) (d : Request) (s : Cpu) : Prop where
  context : ScalarContext base a (s.regs.get .rsp) (s.regs.get .r15) s
  grants : Grants base a (s.regs.get .rsp) d (byteView s.mem)
  digest : s.regs.get .r13 = d.hash
  signature : s.regs.get .r14 = d.sig
  pool : s.regs.get .r15 = base + 6192#64
  live : s.ms = none

variable {base a d} {s t : Cpu}

theorem Station.step (h : Station base a d s) (reg : Saved s t)
    (k : Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920) :
    Station base a d t := by
  refine ⟨?_,?_,reg.digest.trans h.digest,reg.signature.trans h.signature,reg.pool.trans h.pool,reg.live⟩
  · rw [reg.stack,reg.pool]
    exact h.context.transfer k
  · rw [reg.stack]
    exact h.grants.transfer k

theorem Station.keep (h : Station base a d s) (reg : Saved s t)
    (same : t.mem = s.mem) : Station base a d t := by
  have k : Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 := by
    rw [same]
    exact Stable.refl _ _ _
  refine ⟨?_,?_,reg.digest.trans h.digest,reg.signature.trans h.signature,reg.pool.trans h.pool,reg.live⟩
  · rw [reg.stack,reg.pool]
    exact h.context.transfer k
  · rw [reg.stack,same]
    exact h.grants

end Crypto.Secp256k1.Verify.X86_64
