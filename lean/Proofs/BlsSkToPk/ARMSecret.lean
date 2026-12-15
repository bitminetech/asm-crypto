import Proofs.BlsSkToPk.ARMArgs
import Proofs.BlsSkToPk.Scalar
import Proofs.BlsSecretKey.ARMEqual

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

namespace Crypto.BlsSkToPk.ARM64

open Crypto.BlsSecretKey.ARM64 (path serial validKey)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.FrSub (modulusWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.P256.ModAdd.ARM64 (WriteBlock readLimbs)
open Crypto.BlsSecretKey.ARM64 (Reads pool)

def key (s : State) := digestAt s.mem (s.readReg64 .x0)
def secretOut (s : State) := runDecoded (path (accepted (key s))) s

theorem secret_effect (s : State)
    (input : Reads s.mem (s.readReg64 .x0)) (constant : Reads s.mem (pool s))
    (literal : readLimbs s.mem (pool s) = modulusWords)
    (writable : WriteBlock s.mem (s.readReg64 .x1)) :
    let t := secretOut s
    t.pc = s.readReg64 .lr ∧ t.readReg64 .x0 = status (key s) ∧
    t.sp = s.sp ∧ t.status = s.status ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.mem = parsed s.mem (s.readReg64 .x0) (s.readReg64 .x1) := by
  have res := serial s input constant literal writable (accepted (key s)) (accepted_iff _)
  have keep (ok : Bool) : Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved s (runDecoded (path ok) s) := by
    apply decoded_register_frame
    cases ok <;> decide +kernel
  exact ⟨res.nativeReturn,res.status.trans (accepted_status _).symm,res.stack,res.live,
    (keep (accepted (key s))).regs 20 (by decide),res.memory⟩

end Crypto.BlsSkToPk.ARM64
