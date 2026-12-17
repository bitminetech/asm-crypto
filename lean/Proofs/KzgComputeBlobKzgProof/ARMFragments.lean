import Proofs.KzgComputeBlobKzgProof.ARMCode
import Proofs.KzgFrPow.ARMSetup
import Proofs.KzgProofImpl.ARMLinked
import Proofs.BlsG1Compress.ARMLinked
import Proofs.KzgBlobToPoly.ARMInvocation
set_option autoImplicit false

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation address_delta loaded_fetch_of_fetch)
open Crypto.ARM64.Linked (LinkedExecution replay_linked Operation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)

open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem saveCode decodedEvents)
open Crypto.Poly1305.ARM64 (run_append call_state fragment_replay checkStraightLine_permitted decodeAt)
open Crypto.X25519.Mul.ARM64 (mov movz)


set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
inductive Code where
  | wrapper
  | parser (part : Crypto.Kzg.BlobToPoly.ARM64.Image)
  | opening (part : Crypto.Kzg.ProofImpl.ARM64.Part)
  | compress (part : Crypto.BlsG1Compress.ARM64.Image)

def imageAt (base : Word) : Code → Arm64.Program
  | .wrapper => image base
  | .parser part => Crypto.Kzg.BlobToPoly.ARM64.imageAt (parseBase base) part
  | .opening part => Crypto.Kzg.ProofImpl.ARM64.imageAt (openingBase base) part
  | .compress part => Crypto.BlsG1Compress.ARM64.imageAt (compressBase base) part

theorem jump {base : Word} {s : State} {off : Nat} {op : Instr}
    (decoded : Crypto.Poly1305.ARM64.decodeAt image off = some op)
    (allowed : Crypto.ARM64.Linked.Operation op)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2^64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running)
    (nextLive : (execute op s).status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation op s] (execute op s) := by
  have offset : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have declared : (imageAt base .wrapper).fetch s.pc = some op := by
    change (((imageAt base .wrapper).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [offset]
    exact decoded
  exact .step (routine := .wrapper) allowed live declared (loaded_fetch_of_fetch loaded declared)
    (.nil _ nextLive)


open Crypto.Poly1305.ARM64 (checkStraightLine)
theorem straight {base : Word} {s : State} {site : Nat} {ops : List Instr}
    (checked : checkStraightLine image site ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 site)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨events,path⟩ := fragment_replay checked pc loaded live
  rw [← path.decoded_events]
  exact replay_linked (imageAt := imageAt base) (routine := Code.wrapper) path (checkStraightLine_permitted checked)

theorem enter_checked : checkStraightLine image 0 enterCode = true := by decide +kernel
theorem validate_checked : checkStraightLine image 64 prepareValidate = true := by decide +kernel
theorem parse_checked : checkStraightLine image 88 prepareParse = true := by decide +kernel
theorem hash_checked : checkStraightLine image 108 prepareHash = true := by decide +kernel
theorem opening_checked : checkStraightLine image 140 prepareOpening = true := by decide +kernel
theorem compress_checked : checkStraightLine image 168 prepareCompress = true := by decide +kernel
theorem success_checked : checkStraightLine image 180 success = true := by decide +kernel
theorem capacity_decoded : decodeAt image 60 = some (capacityBranch) := by decide +kernel
theorem validate_decoded : decodeAt image 80 = some (validateCall) := by decide +kernel
theorem invalid_decoded : decodeAt image 84 = some (invalidBranch) := by decide +kernel
theorem parse_decoded : decodeAt image 100 = some (parseCall) := by decide +kernel
theorem status_decoded : decodeAt image 104 = some (statusBranch) := by decide +kernel
theorem hash_decoded : decodeAt image 136 = some (hashCall) := by decide +kernel
theorem opening_decoded : decodeAt image 164 = some (openingCall) := by decide +kernel
theorem compress_decoded : decodeAt image 176 = some (compressCall) := by decide +kernel
theorem short_decoded : decodeAt image 212 = some (movz .x0 1) := by decide +kernel
theorem bad_decoded : decodeAt image 244 = some (movz .x0 13) := by decide +kernel

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
