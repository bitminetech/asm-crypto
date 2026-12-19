import Proofs.BlsSkToPk.ARMSecret
import Proofs.BlsSign.Scalar
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

namespace Crypto.BlsSign.ARM64

open Crypto.BlsSecretKey.ARM64 (path serial validKey)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.FrSub (modulusWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.P256.ModAdd.ARM64 (WriteBlock readLimbs)
open Crypto.BlsSecretKey.ARM64 (Reads pool)

open Crypto.BlsSkToPk (accepted accepted_iff accepted_status status parsed)
open Crypto.BlsSkToPk.ARM64 (key secretOut)

theorem secret_effect (s : State)
    (input : Reads s.mem (s.readReg64 .x0)) (constant : Reads s.mem (pool s))
    (literal : readLimbs s.mem (pool s) = modulusWords)
    (writable : WriteBlock s.mem (s.readReg64 .x1)) :
    let t := secretOut s
    t.pc = s.readReg64 .lr ∧ t.readReg64 .x0 = BlsSkToPk.status (key s) ∧
    t.sp = s.sp ∧ t.status = s.status ∧ Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved s t ∧
    t.mem = BlsSkToPk.parsed s.mem (s.readReg64 .x0) (s.readReg64 .x1) := by
  have res := serial s input constant literal writable (accepted (key s)) (accepted_iff _)
  have keep (ok : Bool) : Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved s (runDecoded (path ok) s) := by
    apply decoded_register_frame
    cases ok <;> decide +kernel
  exact ⟨res.nativeReturn,res.status.trans (accepted_status _).symm,res.stack,res.live,
    keep (accepted (key s)),res.memory⟩

#print axioms secret_effect

end Crypto.BlsSign.ARM64
