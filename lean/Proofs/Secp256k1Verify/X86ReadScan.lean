import Proofs.Secp256k1Verify.X86Scan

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

attribute [local irreducible] runOps parentTrace
variable {base a b d} {s t : Cpu} {q : PointMul.Point}

theorem Scan.readR (h : Scan base a d q 0 59 s) :
    Walk base a s (parentTrace (loadInput .firstHalf) s) (runOps (loadInput .firstHalf) s) 8 ∧
    Scan base a d q 0 86 (runOps (loadInput .firstHalf) s) ∧
    (limbs (runOps (loadInput .firstHalf) s)).value = d.r := by
  have addr : Source.address .firstHalf s = d.sig := by
    simp [Source.address,Source.base,Source.off,h.signature]
  have reg := input_saved .firstHalf s h.live
  have eff := read_input .firstHalf s h.live
  have replay : LinkedReplay (family base) a s (parentTrace (loadInput .firstHalf) s) (runOps (loadInput .firstHalf) s) := by
    exact fragment_replay readR_checked h.pc h.context.point.code.loaded h.context.point.code.rights
      (source_grants .firstHalf h.live (by rw [addr];exact h.grants.first)) reg.live
  have step := h.advance reg eff.memory (next := 86)
    (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay (by rw [ECDH.X86_64.parent_trace_length])
  exact ⟨step.1,step.2,by rw [eff.words,digest_words_value,addr,h.grants.data.first]⟩

theorem Scan.readS (h : Scan base a d q 1 169 s) :
    Walk base a s (parentTrace (loadInput .secondHalf) s) (runOps (loadInput .secondHalf) s) 8 ∧
    Scan base a d q 1 197 (runOps (loadInput .secondHalf) s) ∧
    (limbs (runOps (loadInput .secondHalf) s)).value = d.z := by
  have addr : Source.address .secondHalf s = (d.sig + 32#64) := by
    simp [Source.address,Source.base,Source.off,h.signature]
  have reg := input_saved .secondHalf s h.live
  have eff := read_input .secondHalf s h.live
  have replay : LinkedReplay (family base) a s (parentTrace (loadInput .secondHalf) s) (runOps (loadInput .secondHalf) s) := by
    exact fragment_replay readS_checked h.pc h.context.point.code.loaded h.context.point.code.rights
      (source_grants .secondHalf h.live (by rw [addr];exact h.grants.second)) reg.live
  have step := h.advance reg eff.memory (next := 197)
    (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay (by rw [ECDH.X86_64.parent_trace_length])
  exact ⟨step.1,step.2,by rw [eff.words,digest_words_value,addr,h.grants.data.second]⟩

theorem Scan.readE (h : Scan base a d q 2 287 s) :
    Walk base a s (parentTrace (loadInput .digest) s) (runOps (loadInput .digest) s) 8 ∧
    Scan base a d q 2 315 (runOps (loadInput .digest) s) ∧
    (limbs (runOps (loadInput .digest) s)).value = d.e := by
  have addr : Source.address .digest s = d.hash := by
    simp [Source.address,Source.base,Source.off,h.digest]
  have reg := input_saved .digest s h.live
  have eff := read_input .digest s h.live
  have replay : LinkedReplay (family base) a s (parentTrace (loadInput .digest) s) (runOps (loadInput .digest) s) := by
    exact fragment_replay readE_checked h.pc h.context.point.code.loaded h.context.point.code.rights
      (source_grants .digest h.live (by rw [addr];exact h.grants.hash)) reg.live
  have step := h.advance reg eff.memory (next := 315)
    (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay (by rw [ECDH.X86_64.parent_trace_length])
  exact ⟨step.1,step.2,by rw [eff.words,digest_words_value,addr,h.grants.data.hash]⟩

end Crypto.Secp256k1.Verify.X86_64
