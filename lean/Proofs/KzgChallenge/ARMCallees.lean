import Proofs.KzgChallenge.ARMSha
import Proofs.KzgChallenge.ARMDigest
import Proofs.KzgChallenge.Workspace

set_option autoImplicit false

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (ShaResources ShaCallResult establish_sha_entry sha_actual_call)
open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.FrSub (ScalarBytes)

theorem digest_from_memory (m : Arm64.Memory) (p : BitVec 64) (value : ScalarBytes)
    (agrees : memoryBytes32 m p = value.map UInt8.toBitVec) :
    digestAt m p = value := by
  apply Vector.ext
  intro i hi
  have byte := congrArg (fun v : Vector (BitVec 8) 32 => UInt8.ofBitVec v[i]) agrees
  simpa [memoryBytes32, digestAt, _root_.AES128GHASH.RV64.octets] using byte

theorem execute_hash (image : Image) (base : BitVec 64) (slow : image.fast = false) (s : State) (blob : Blob)
    (commitment : Bytes48) (pc : s.pc = address image base .hash) (live : s.status = .Running)
    (workspace : EncodedByteList s.mem (s.readReg64 .x0) (message blob commitment))
    (resources : ShaResources (address image base .hash) s 131200) :
    ∃ out events, LinkedExecution (text image base) s events out ∧
      ShaCallResult (address image base .hash) s out (message blob commitment) events ∧
      digestAt out.mem (s.readReg64 .x1) = (Crypto.Reference.sha256 (message blob commitment)).2 := by
  have length : (message blob commitment).bytes.size < 2 ^ 61 := by rw [message_size]; decide
  have entry := establish_sha_entry (message_well_formed blob commitment)
    (by change 131200 ≤ 131200; decide) (by change 131200 < 2 ^ 64; decide)
    length workspace resources pc live
  obtain ⟨out, events, result⟩ := sha_actual_call entry
  exact ⟨out, events, sha_in_linked_image slow (image := image) (base := base) result, result,
    digest_from_memory _ _ _ result.digest⟩

end Crypto.Kzg.Challenge.ARM64
