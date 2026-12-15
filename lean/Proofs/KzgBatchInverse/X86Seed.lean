import Proofs.KzgFrPow.X86Public
import Proofs.KzgBatchInverse.X86EntryTrace

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
variable {c : Context} {s t : Cpu}
open Crypto.Poly1305.X86_64 (data_grants_append execute_append)
open Crypto.Kzg.FrPow.X86_64 (OneAccess copy_one_grants)
open Crypto.Kzg.FrInverse.X86_64 (setAccumulator copyOne copies_one_effect)

theorem Ready.literalGrants (h : Ready c s) (b : Begun c s) :
    DataGrants c.auth (setup c.adx) s := by
  rw [setup_bytes,data_grants_append,data_grants_append,execute_append,select_effect _ s c.base b.pc b.live]
  refine ⟨⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,
    copy_one_grants _ (by exact b.live) ?_ ?_⟩,⟨[],rfl,by simp⟩,trivial⟩
  · rintro off fit _ ⟨j,hj,rfl⟩
    change j < 8 at hj
    have hit := h.oneRead _ (caller_region_contains_offset _ h.oneValid (off+j)
      (by change off+j < 32;omega))
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at hit
    exact hit
  · rintro off fit _ ⟨j,hj,rfl⟩
    change j < 8 at hj
    have hit := h.write _ (.inl (h.layout.good.blocks.2.2.2.1 _
      (caller_region_contains_offset _ h.layout.product.valid (off+j) (by change off+j < 32;omega))))
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at hit
    change canonical (s.regs.get .rsp + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = true ∧
      c.auth.writable (s.regs.get .rsp + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
    rw [b.stack];exact hit

theorem Ready.configure (h : Ready c s) (b : Begun c s) :
    Setup c.adx c.base s (execute (setup c.adx) s) := by
  exact setup_effect c.adx c.base s b.pc b.live h.oneValid (by rw [b.stack];exact h.layout.product.valid)
    (by rw [b.stack];exact h.oneApart)

theorem Ready.seed (h : Ready c s) (b : Begun c s) (k : Setup c.adx c.base s t) :
    Stored c.frame.product (view s) (view t) (encodeValue Fr.one) := by
  rw [← h.oneValue]
  unfold view
  rw [k.memory,b.stack]
  exact stored_copy _ _ h.layout.product.valid rfl c.one.base

theorem Active.configure (h : Active c s) (b : Begun c s) :
    c.Path s (parentTrace (setup c.adx) s) (execute (setup c.adx) s) ∧
    Cursor c 0 67 (execute (setup c.adx) s) ∧
    Stored c.frame.product (view s) (view (execute (setup c.adx) s)) (encodeValue Fr.one) := by
  have k := h.ready.configure b
  have path : c.Path s (parentTrace (setup c.adx) s) (execute (setup c.adx) s) :=
    .main (fragment_replay (setup_ok c.adx) b.pc h.ready.code h.ready.rights (h.ready.literalGrants b) k.live)
  have store := h.ready.seed b k
  have g := h.ready.layout.good.blocks
  exact ⟨path,⟨⟨k.live,k.stack.trans b.stack,k.dest.trans b.dest,k.source.trans b.source,
    k.count.trans b.count,k.index⟩,h.stack path store.frame g.2.2.2.1 g.2.2.2.2.2.1,k.pc⟩,store⟩

end Crypto.Kzg.BatchInverse.X86_64
