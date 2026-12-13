import Proofs.HMACSHA256.ARM64FinishEqual
import Proofs.HMACSHA256.X86FinishEqual
import Proofs.HMACSHA256.RISCV64FinishEqual
import Proofs.SHA256.AllEqual

namespace Crypto.HMACFinish

open Crypto.Reference Crypto.Baseline Crypto.HMACSHA256
open KeyProfile

theorem arm64_scalar_equal (os : System) : Stateless.Equal (ARM64.hmac_finish.requirements false os) :=
  ARM64.hmac_finish.equal false os

theorem arm64_sha_equal (os : System) : Stateless.Equal (ARM64.hmac_finish.requirements true os) :=
  ARM64.hmac_finish.equal true os

theorem x86_64_scalar_equal (os : System) : Stateless.Equal (X86_64.hmac_finish.requirements false os) :=
  X86_64.hmac_finish.equal false os

theorem x86_64_sha_equal (os : System) : Stateless.Equal (X86_64.hmac_finish.requirements true os) :=
  X86_64.hmac_finish.equal true os

theorem riscv64_equal : Stateless.Equal RISCV64.hmac_finish.narrowRequirements :=
  RISCV64.hmac_finish.narrow_equal

theorem reference_digest (input : ByteList) (key : HmacKeyBlock) :
    hmacFinish input key = EthLib.Cryptography.Hash.Sha256.hash32
      (EthLib.Cryptography.Hash.Hmac.xorPad (EthLib.Base.packBytes key) EthLib.Cryptography.Hash.Hmac.OPAD ++
        EthLib.Cryptography.Hash.Sha256.hash input.bytes) := rfl

theorem arm64_framed (fast : Bool) (os : System) {base} (c : ARM64.hmac_finish.Invocation fast os base)
    (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Execution env tick out trace ∧ out.fpcr = c.state.fpcr ∧ c.Result out := by
  obtain ⟨out, trace, run, result⟩ := (ARM64.hmac_finish.equal fast os).concurrentExecution c env tick
  exact ⟨out, trace, run, result.1.fpcr, result⟩

end Crypto.HMACFinish
