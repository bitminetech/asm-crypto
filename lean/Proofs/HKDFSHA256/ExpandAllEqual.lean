import Proofs.HKDFSHA256.ARM64ExpandProfileEqual
import Proofs.HKDFSHA256.X86ExpandProfileEqual
import Proofs.HKDFSHA256.RISCV64ExpandScheduled
import Proofs.HMACSHA256.KeyAllEqual
import Proofs.HMACSHA256.FinishAllEqual

namespace Crypto.HKDFExpand

open Crypto.Baseline Crypto.HKDFSHA256
open Crypto.HMACSHA256.KeyProfile (System)

theorem arm64_scalar_equal (os : System) : Stateless.Equal (ARM64.profileRequirements false os) :=
  ARM64.profile_expand_equal false os

theorem arm64_sha_equal (os : System) : Stateless.Equal (ARM64.profileRequirements true os) :=
  ARM64.profile_expand_equal true os

theorem x86_64_scalar_equal (os : System) : Stateless.Equal (X86_64.profileRequirements false os) :=
  X86_64.profile_expand_equal false os

theorem x86_64_sha_equal (os : System) : Stateless.Equal (X86_64.profileRequirements true os) :=
  X86_64.profile_expand_equal true os

theorem riscv64_equal : Stateless.Equal RISCV64.hkdf_expand.scheduledRequirements :=
  RISCV64.hkdf_expand.scheduled_equal

theorem arm64_framed (fast : Bool) (os : System) {base} (c : ARM64.ProfileInvocation fast os base)
    (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Execution env tick out trace ∧ out.fpcr = c.state.fpcr ∧
      Crypto.HMACSHA256.ARM64.FinishPlatform c.state.cpu out.cpu ∧ c.Outcome out := by
  obtain ⟨out, trace, ran, result⟩ := ARM64.profileExpandConcurrent fast os c env tick
  exact ⟨out, trace, ran, result.2.1, result.2.2, result⟩

end Crypto.HKDFExpand
