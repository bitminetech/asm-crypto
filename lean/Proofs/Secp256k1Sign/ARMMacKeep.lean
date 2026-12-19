import Proofs.Secp256k1Sign.ARMMacPath
import Proofs.Secp256k1Sign.MacRight

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open Crypto.HMACSHA256.ARM64
open Crypto.Baseline (Authority)

attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32

open ECDH.ARM64 (Reads)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)

attribute [local irreducible] runDecoded decodedEvents

variable {fast os base auth fpcr j s c events t}

theorem MacPath.retain (h : MacPath fast os base auth fpcr j s c events t)
    (hi : (s.sp).toNat + 1000 ≤ 2^64)
    {d e : Nat} (frame : SigningFrame s.mem (s.sp) d e) :
    SigningFrame t.mem (t.sp) d e := by
  rw [h.result.stack]
  exact h.result.effect.signing hi frame

theorem MacPath.step (h : MacPath fast os base auth fpcr j s c events t) {a}
    (before : SlotsAt s.mem (s.sp) a) :
    SlotsAt t.mem (t.sp) a := by
  rw [h.result.stack]
  exact h.result.effect.slots before

theorem MacPath.grants (h : MacPath fast os base auth fpcr j s c events t) :
    Crypto.HMACSHA256.ARM64.GrantsPreserved s.mem t.mem := by
  cases h with
  | @run xs o core _ _ =>
    have front : Crypto.HMACSHA256.ARM64.GrantsPreserved s.mem (macEntry os j s).mem := by
      rw [core.front.called.memory,core.front.setup.memory]
      exact prepare_rights _ _ _ _ _
    have middle : Crypto.HMACSHA256.ARM64.GrantsPreserved (macEntry os j s).mem o.cpu.mem := by
      exact mac_preserves_grants core.serial
    have last : TagSaved (replacesKey j) o.cpu (macEnd j o) :=
      save_tag_effect _ _ core.tag_access.1 core.tag_access.2
    rw [last.memory]
    exact (front.trans middle).trans (tag_rights _ _ _)

end Crypto.Secp256k1.Sign.ARM64
