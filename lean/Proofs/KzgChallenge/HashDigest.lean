import Proofs.KzgChallenge.Workspace
import Proofs.ARM64.ImportedCallerEntry
import Proofs.KzgFrFromDigest.Encoding

namespace Crypto.Kzg.Challenge

open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.FrSub (ScalarBytes)
open Crypto.ARM64.Imported (memoryBytes32)

theorem digest_matches (m : Arm64.Memory) (p : BitVec 64) (value : ScalarBytes)
    (agrees : memoryBytes32 m p = value.map UInt8.toBitVec) :
    digestAt m p = value := by
  apply Vector.ext
  intro i hi
  have byte := congrArg (fun v : Vector (BitVec 8) 32 => UInt8.ofBitVec v[i]) agrees
  simpa [memoryBytes32, digestAt, _root_.AES128GHASH.RV64.octets] using byte

end Crypto.Kzg.Challenge
