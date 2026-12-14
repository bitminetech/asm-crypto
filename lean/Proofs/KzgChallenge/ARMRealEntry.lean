import Proofs.KzgChallenge.ARMHashEntry
import Proofs.KzgChallenge.ARMGrants
import Proofs.BlsFp12Mul.ARMBorrowView

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

namespace Crypto.Kzg.Challenge.ARM64
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_live view_sp view_pc
  restrict_byte_read restrict_byte_write restore_linked_path view_scoped)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 restricted_read8 restricted_read restricted_write)
open Crypto.HMACSHA256 (EncodedByteList)
open Arm64 (State)

variable {image : Image} {base : Word} {c : Invocation image base} {outBlob real : State}

private theorem real_read {sc : BorrowScope} {m : Arm64.Memory} {p : Word} (hit : sc.protected p)
    (granted : (restrictMem sc m).canRead p 1 = true) : m.canRead p 1 = true := by
  have reach (i : Nat) (h : i < 1) : sc.protected (p + BitVec.ofNat 64 i) := by
    have eq : i = 0 := by omega
    simpa only [eq, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit
  exact (restricted_read reach).symm.trans granted

private theorem real_write {sc : BorrowScope} {m : Arm64.Memory} {p : Word} (hit : sc.exclusive p)
    (granted : (restrictMem sc m).canWrite p 1 = true) : m.canWrite p 1 = true := by
  have reach (i : Nat) (h : i < 1) : sc.exclusive (p + BitVec.ofNat 64 i) := by
    have eq : i = 0 := by omega
    simpa only [eq, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit
  exact (restricted_write reach).symm.trans granted

theorem hash_real_entry (fast : image.fast = true)
    (progress : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192)
    {events : List InstructionObservation}
    (ran : LinkedExecution (text image base) c.original events real)
    (project : hashEntry image base outBlob = view (scope image base c.cpu) real) :
    Accelerated.Resources (scope image base c.cpu) (address image base .hash) c.cpu.sp
      (scratchData c.cpu) real c.blob c.commitment := by
  let code : Region := ⟨address image base .hash, 960⟩
  have codeIn : code ∈ sharedRegions image base c.cpu := by
    have eq : code = hashRegion image base := by simp [code, hashRegion, fast]
    rw [eq]
    simp [sharedRegions]
  have workIn : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have stackIn : frame c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have regs := hash_entry_regs c outBlob progress
  have pc : (hashEntry image base outBlob).pc = address image base .hash := rfl
  rw [project] at regs pc
  have readable (p : Word) (h : (scope image base c.cpu).protected p) : real.mem.canRead p 1 = true := by
    have read : (hashEntry image base outBlob).mem.canRead p 1 = true :=
      committed_preserves_read c outBlob progress p 1 (c.readable p h)
    rw [project] at read
    exact real_read h read
  have writable (p : Word) (h : (scope image base c.cpu).exclusive p) : real.mem.canWrite p 1 = true := by
    have write : (hashEntry image base outBlob).mem.canWrite p 1 = true := by
      change (committed outBlob).mem.canWrite p 1 = true
      rw [committed_preserves_write c outBlob progress]
      exact c.write p h
    rw [project] at write
    exact real_write h write
  have encoded : EncodedByteList (hashEntry image base outBlob).mem (scratchData c.cpu)
      (message c.blob c.commitment) := transcript_encoded c outBlob progress
  rw [project] at encoded
  refine ⟨pc, regs.2.2.2.2.2.2, regs.1, regs.2.1, regs.2.2.2.2.1, c.stackAvailable, c.stackAligned,
    c.aligned (workRegion c.cpu) (by simp), c.exclusive_valid workIn, c.shared_valid codeIn,
    c.frameWork, c.borrow _ stackIn _ codeIn, c.borrow _ workIn _ codeIn, ?_, ?_,
    fun p hp => ⟨_, codeIn, hp⟩, fun p hp => ⟨_, workIn, hp⟩, fun p hp => ⟨_, stackIn, hp⟩,
    readable, writable⟩
  · simpa only [text, fast, if_true] using ran.keeps_code (c.originalCode .hash)
  · exact ⟨(restricted_read64 _ _ _).symm.trans encoded.size, (restricted_read64 _ _ _).symm.trans encoded.offset,
      (restricted_read64 _ _ _).symm.trans encoded.count,
      fun j => (restricted_read8 _ _ _).symm.trans (encoded.bytes j)⟩

theorem real_digest (sc : BorrowScope) (m : Arm64.Memory) (p : Word) :
    Crypto.Kzg.FrFromDigest.digestAt (restrictMem sc m) p = Crypto.Kzg.FrFromDigest.digestAt m p := by
  simp only [Crypto.Kzg.FrFromDigest.digestAt, _root_.AES128GHASH.RV64.octets, restricted_read8]

end Crypto.Kzg.Challenge.ARM64
