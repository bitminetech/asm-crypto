import Proofs.HMACSHA256.ARM64AcceleratedKeyEqual
import Proofs.HMACSHA256.ARM64ScalarKeyEqual
import Proofs.HMACSHA256.ARM64KeyFullSerial
import Proofs.HMACSHA256.X86AcceleratedKeyEqual
import Proofs.HMACSHA256.X86ScalarKeyEqual
import Proofs.HMACSHA256.X86KeyFullSerial
import Proofs.HMACSHA256.RISCV64KeyEqual
import Proofs.SHA256.AllEqual

namespace Crypto.HMACKey

open Crypto.Reference Crypto.Baseline Crypto.HMACSHA256
open KeyProfile

def armScalarRequirements (os : System) : Stateless.Requirements :=
  { ARM64.hmac_key.scalarRequirements os with
    referenceAndSafety := ARM64.hmac_key.ScalarReference os ∧
      ∀ {base} (c : ARM64.hmac_key.ScalarInvocation os base), ∃ out,
        ARM64.ProfileSerialSteps false os base c.state out c.input ∧ ARM64.ProfileSerialResult false c.state out c.input }

def armSHARequirements (os : System) : Stateless.Requirements :=
  { ARM64.hmac_key.acceleratedRequirements os with
    referenceAndSafety := ARM64.hmac_key.AcceleratedReference os ∧
      ∀ {base} (c : ARM64.hmac_key.AcceleratedInvocation os base), ∃ out,
        ARM64.ProfileSerialSteps true os base c.state out c.input ∧ ARM64.ProfileSerialResult true c.state out c.input }

def x86ScalarRequirements (os : System) : Stateless.Requirements :=
  { X86_64.hmac_key.scalarRequirements os with
    referenceAndSafety := X86_64.hmac_key.ScalarReference os ∧
      ∀ {base} (c : X86_64.hmac_key.ScalarInvocation os base), ∃ out,
        X86_64.ProfileSerialSteps false os base c.state out c.input c.extent c.authority ∧
        X86_64.ProfileSerialResult false c.state out c.input }

def x86SHARequirements (os : System) : Stateless.Requirements :=
  { X86_64.hmac_key.acceleratedRequirements os with
    referenceAndSafety := X86_64.hmac_key.AcceleratedReference os ∧
      ∀ {base} (c : X86_64.hmac_key.AcceleratedInvocation os base), ∃ out,
        X86_64.ProfileSerialSteps true os base c.state out c.input c.extent c.authority ∧
        X86_64.ProfileSerialResult true c.state out c.input }

theorem arm64_scalar_equal (os : System) : Stateless.Equal (armScalarRequirements os) :=
  let h := ARM64.hmac_key.scalar_equal os
  ⟨⟨h.referenceAndSafety, fun c => ARM64.profile_key_full_serial false os _ c.state c.input c.extent c.authority c.caller⟩,
    h.concurrentExecution, h.publicControlAndAddresses, h.permittedDisclosures, h.instructionTiming, h.leafAndEffects⟩

theorem arm64_sha_equal (os : System) : Stateless.Equal (armSHARequirements os) :=
  let h := ARM64.hmac_key.accelerated_equal os
  ⟨⟨h.referenceAndSafety, fun c => ARM64.profile_key_full_serial true os _ c.state c.input c.extent c.authority c.caller⟩,
    h.concurrentExecution, h.publicControlAndAddresses, h.permittedDisclosures, h.instructionTiming, h.leafAndEffects⟩

theorem x86_64_scalar_equal (os : System) : Stateless.Equal (x86ScalarRequirements os) :=
  let h := X86_64.hmac_key.scalar_equal os
  ⟨⟨h.referenceAndSafety, fun c => X86_64.profile_key_full_serial false os _ c.state c.input c.extent c.authority c.caller⟩,
    h.concurrentExecution, h.publicControlAndAddresses, h.permittedDisclosures, h.instructionTiming, h.leafAndEffects⟩

theorem x86_64_sha_equal (os : System) : Stateless.Equal (x86SHARequirements os) :=
  let h := X86_64.hmac_key.accelerated_equal os
  ⟨⟨h.referenceAndSafety, fun c => X86_64.profile_key_full_serial true os _ c.state c.input c.extent c.authority c.caller⟩,
    h.concurrentExecution, h.publicControlAndAddresses, h.permittedDisclosures, h.instructionTiming, h.leafAndEffects⟩

theorem riscv64_equal : Stateless.Equal RISCV64.hmac_key.narrowRequirements :=
  RISCV64.hmac_key.narrow_equal

theorem reference_byte (input : ByteList) (i : Fin 64) :
    (hmacKey input)[i.val] = (EthLib.Cryptography.Hash.Hmac.blockKey input.bytes)[i.val]! := by
  rw [← pack_hmacKey, getElem!_pos _ _ (by
    change i.val < (hmacKey input).toArray.size
    rw [Vector.size_toArray]
    exact i.isLt)]
  rfl

theorem arm64_sha_framed (os : System) {base} (c : ARM64.hmac_key.AcceleratedInvocation os base)
    (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Execution env tick out trace ∧ out.fpcr = c.state.fpcr ∧ c.Result out := by
  obtain ⟨out, trace, run, result⟩ := (arm64_sha_equal os).concurrentExecution c env tick
  exact ⟨out, trace, run, result.1.fpcr, result⟩

end Crypto.HMACKey
