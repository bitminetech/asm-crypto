import Proofs.HKDFSHA256.ARM64ProfileExtractEqual
import Proofs.HKDFSHA256.X86ProfileExtractEqual
import Proofs.HKDFSHA256.RISCV64ExtractSailEqual
import Proofs.HKDFSHA256.Reference
import Proofs.HMACSHA256.EntryAllEqual

namespace Crypto.HKDFExtract

open Crypto.Baseline Crypto.HKDFSHA256
open Crypto.HMACSHA256.KeyProfile (System)

theorem arm64_scalar_equal (os : System) : Stateless.Equal (ARM64.hkdf_extract_profile.requirements false os) :=
  ARM64.hkdf_extract_profile.equal false os

theorem arm64_sha_equal (os : System) : Stateless.Equal (ARM64.hkdf_extract_profile.requirements true os) :=
  ARM64.hkdf_extract_profile.equal true os

theorem x86_64_scalar_equal (os : System) : Stateless.Equal (X86_64.hkdf_extract_profile.requirements false os) :=
  X86_64.hkdf_extract_profile.equal false os

theorem x86_64_sha_equal (os : System) : Stateless.Equal (X86_64.hkdf_extract_profile.requirements true os) :=
  X86_64.hkdf_extract_profile.equal true os

theorem riscv64_equal : Stateless.Equal RISCV64.hkdf_extract_profile.sailRequirements :=
  RISCV64.hkdf_extract_profile.sail_equal

theorem arm64_framed (fast : Bool) (os : System) {base} (c : ARM64.hkdf_extract_profile.Invocation fast os base)
    (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Execution env tick out trace ∧ out.fpcr = c.state.fpcr ∧
      Crypto.HMACSHA256.ARM64.FinishPlatform c.state.cpu out.cpu ∧ c.Result out :=
  ARM64.hkdf_extract_profile.framed c env tick

end Crypto.HKDFExtract
