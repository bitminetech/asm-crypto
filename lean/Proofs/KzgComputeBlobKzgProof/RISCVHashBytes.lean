import Proofs.KzgComputeBlobKzgProof.RISCVHashSpace

set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Addr} {s t u v : CPU} {size tick : Nat}

variable {c : Invocation rom base s size} {d : Invocation rom base t size}
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Kzg.Challenge.RISCV64 (blobRegion commitmentRegion)

private theorem vector_byte {n : Nat} (v : Vector UInt8 n) (i : Fin n) :
    (ByteArray.mk v.toArray)[i.val]!.toBitVec = v[i.val].toBitVec := by
  have valid : i.val < (ByteArray.mk v.toArray).size := by
    simpa only [ByteArray.size,Vector.size_toArray] using i.isLt
  rw [getElem!_pos (ByteArray.mk v.toArray) i.val valid]
  rfl

theorem HashArgs.blob_bytes (args : HashArgs base s u size) (h : Intact c u) (i : Fin 131072) :
    u.mem.read8 ((blobRegion u).base + BitVec.ofNat 64 i.val) =
      (ByteArray.mk (source s).toArray)[i.val]!.toBitVec := by
  rw [args.blob_area,vector_byte _ i]
  have same := h.shared _ (.inl (caller_region_contains_offset _ c.mapping.input i.val i.isLt))
  refine Eq.trans (read8_of_cell _ same) ?_
  simp only [source,Crypto.Kzg.BlobToPoly.RISCV64.inputVector,EthLib.Cryptography.Kzg.Constants.BYTES_PER_FIELD_ELEMENT,Nat.reduceMul,Vector.getElem_ofFn,UInt8.toBitVec_ofBitVec]
  all_goals rfl

theorem HashArgs.key_bytes (args : HashArgs base s u size) (h : Intact c u) (i : Fin 48) :
    u.mem.read8 ((commitmentRegion u).base + BitVec.ofNat 64 i.val) =
      (ByteArray.mk (commitmentBytes s).toArray)[i.val]!.toBitVec := by
  rw [args.commit_area,vector_byte _ i]
  have same := h.shared _ (.inr (.inr (.inl (caller_region_contains_offset _ c.mapping.encoded i.val i.isLt))))
  refine Eq.trans (read8_of_cell _ same) ?_
  simp only [commitmentBytes,Crypto.ChaCha20.readBytes,Vector.getElem_ofFn,UInt8.toBitVec_ofBitVec]
  all_goals rfl

#print axioms HashArgs.blob_bytes
end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
