import Proofs.Secp256k1Verify.RISCVScan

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

attribute [local irreducible] runOps observations
variable {base d} {s t : CPU} {q : PointMul.Point}

theorem Scan.readR (h : Scan base d q 0 86 s) :
    Walk base s (observations (loadInput .firstHalf) s) (runOps (loadInput .firstHalf) s) 88 ∧
    Scan base d q 0 382 (runOps (loadInput .firstHalf) s) ∧
    (scalarWords (runOps (loadInput .firstHalf) s)).value = d.r := by
  have addr : Source.address .firstHalf s = d.sig := by
    simpa [Source.address,Source.base,Source.off] using h.signature
  have reg := input_saved .firstHalf s
  have eff := read_input .firstHalf s
  have replay : Replay (program base) s (observations (loadInput .firstHalf) s) (runOps (loadInput .firstHalf) s) := by
    exact fragment_replay (readR_checked base) h.pc h.context.point.code h.context.point.exec
      (source_grants .firstHalf s (by rw [addr];exact h.grants.first))
  have step := h.advance reg eff.memory (next := 382)
    (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay (by rw [PointMul.RISCV64.observations_length])
  exact ⟨step.1,step.2,by rw [eff.words,digest_words_value,addr,h.grants.data.first]⟩

theorem Scan.readS (h : Scan base d q 1 486 s) :
    Walk base s (observations (loadInput .secondHalf) s) (runOps (loadInput .secondHalf) s) 88 ∧
    Scan base d q 1 782 (runOps (loadInput .secondHalf) s) ∧
    (scalarWords (runOps (loadInput .secondHalf) s)).value = d.z := by
  have addr : Source.address .secondHalf s = (d.sig + 32#64) := by
    simpa [Source.address,Source.base,Source.off] using congrArg (fun z => z + 32#64) h.signature
  have reg := input_saved .secondHalf s
  have eff := read_input .secondHalf s
  have replay : Replay (program base) s (observations (loadInput .secondHalf) s) (runOps (loadInput .secondHalf) s) := by
    exact fragment_replay (readS_checked base) h.pc h.context.point.code h.context.point.exec
      (source_grants .secondHalf s (by rw [addr];exact h.grants.second))
  have step := h.advance reg eff.memory (next := 782)
    (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay (by rw [PointMul.RISCV64.observations_length])
  exact ⟨step.1,step.2,by rw [eff.words,digest_words_value,addr,h.grants.data.second]⟩

theorem Scan.readE (h : Scan base d q 2 894 s) :
    Walk base s (observations (loadInput .digest) s) (runOps (loadInput .digest) s) 88 ∧
    Scan base d q 2 1190 (runOps (loadInput .digest) s) ∧
    (scalarWords (runOps (loadInput .digest) s)).value = d.e := by
  have addr : Source.address .digest s = d.hash := by
    simpa [Source.address,Source.base,Source.off] using h.digest
  have reg := input_saved .digest s
  have eff := read_input .digest s
  have replay : Replay (program base) s (observations (loadInput .digest) s) (runOps (loadInput .digest) s) := by
    exact fragment_replay (readE_checked base) h.pc h.context.point.code h.context.point.exec
      (source_grants .digest s (by rw [addr];exact h.grants.hash))
  have step := h.advance reg eff.memory (next := 1190)
    (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay (by rw [PointMul.RISCV64.observations_length])
  exact ⟨step.1,step.2,by rw [eff.words,digest_words_value,addr,h.grants.data.hash]⟩

end Crypto.Secp256k1.Verify.RISCV64
