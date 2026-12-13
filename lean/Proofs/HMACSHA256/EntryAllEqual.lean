import Proofs.HMACSHA256.ARM64EntryEqual
import Proofs.HMACSHA256.X86EntryEqual
import Proofs.HMACSHA256.RISCV64EntryEqual
import Proofs.HMACSHA256.EntryReference
import Proofs.HMACSHA256.KeyAllEqual
import Proofs.HMACSHA256.FinishAllEqual

namespace Crypto.HMACEntry

open Crypto.Reference Crypto.Baseline Crypto.HMACSHA256
open KeyProfile

theorem arm64_scalar_equal (os : System) : Stateless.Equal (ARM64.hmac_sha256.requirements false os) :=
  ARM64.hmac_sha256.equal false os

theorem arm64_sha_equal (os : System) : Stateless.Equal (ARM64.hmac_sha256.requirements true os) :=
  ARM64.hmac_sha256.equal true os

theorem x86_64_scalar_equal (os : System) : Stateless.Equal (X86_64.hmac_sha256.requirements false os) :=
  X86_64.hmac_sha256.equal false os

theorem x86_64_sha_equal (os : System) : Stateless.Equal (X86_64.hmac_sha256.requirements true os) :=
  X86_64.hmac_sha256.equal true os

theorem riscv64_equal : Stateless.Equal RISCV64.hmac_sha256.sailRequirements :=
  RISCV64.hmac_sha256.sail_equal

theorem arm64_framed (fast : Bool) (os : System) {base} (c : ARM64.hmac_sha256.Invocation fast os base)
    (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Execution env tick out trace ∧ out.fpcr = c.state.fpcr ∧
      ARM64.FinishPlatform c.state.cpu out.cpu ∧ c.Result out :=
  ARM64.hmac_sha256.framed c env tick

end Crypto.HMACEntry
