import Proofs.KzgComputeChallenge.X86HashSpace

set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size tick : Nat}

variable {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Kzg.Challenge.X86_64 (blobRegion commitmentRegion)

private theorem vector_byte {n : Nat} (v : Vector UInt8 n) (i : Fin n) :
    (ByteArray.mk v.toArray)[i.val]!.toBitVec = v[i.val].toBitVec := by
  have valid : i.val < (ByteArray.mk v.toArray).size := by
    simpa only [ByteArray.size,Vector.size_toArray] using i.isLt
  rw [getElem!_pos (ByteArray.mk v.toArray) i.val valid]
  rfl

theorem HashArgs.blob_bytes (args : HashArgs base s u size) (h : Intact c u) (i : Fin 131072) :
    u.mem.read ((blobRegion u).base + BitVec.ofNat 64 i.val) =
      (ByteArray.mk (inputBlob s).toArray)[i.val]!.toBitVec := by
  rw [args.blob_area,vector_byte _ i]
  have same := h.shared _ (.inl (caller_region_contains_offset _ c.mapping.input i.val i.isLt))
  refine Eq.trans same ?_
  simp only [inputBlob,Crypto.Kzg.BlobToPoly.X86_64.inputVector,EthLib.Cryptography.Kzg.Constants.BYTES_PER_FIELD_ELEMENT,Nat.reduceMul,Vector.getElem_ofFn,UInt8.toBitVec_ofBitVec]
  all_goals rfl

theorem HashArgs.key_bytes (args : HashArgs base s u size) (h : Intact c u) (i : Fin 48) :
    u.mem.read ((commitmentRegion u).base + BitVec.ofNat 64 i.val) =
      (ByteArray.mk (commitment s).toArray)[i.val]!.toBitVec := by
  rw [args.commit_area,vector_byte _ i]
  have same := h.shared _ (.inr ⟨_,commitment_listed c,caller_region_contains_offset _ c.mapping.commitmentValid i.val i.isLt⟩)
  refine Eq.trans same ?_
  simp only [commitment,readCommitment,Vector.getElem_ofFn,UInt8.toBitVec_ofBitVec]
  all_goals rfl

#print axioms HashArgs.blob_bytes
end Crypto.Kzg.ComputeChallenge.X86_64
