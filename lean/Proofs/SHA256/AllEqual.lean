import Proofs.SHA256.ARM64Equal
import Proofs.SHA256.X86Equal
import Proofs.ARM64.NativeEqual
import Proofs.X86_64.NativeEqual
import Proofs.RISCV64.ModeledBaseline
import Proofs.ARM64.SHACaller
import Proofs.ARM64.SHABorrowedReplay
import Proofs.ARM64.SHANativeCall
import Proofs.ARM64.SHAAuthorizedTrace
import Proofs.X86_64.SHACaller
import Proofs.X86_64.SHAConfidentiality
import Proofs.X86_64.SHAScheduled
import Proofs.RISCV64.SailFullCall

namespace Crypto.SHA256

theorem arm64_sha_equal : Crypto.Baseline.Stateless.Equal ARM64.SHA.requirements :=
  ARM64.SHA.equal

theorem x86_64_sha_equal : Crypto.Baseline.Stateless.Equal X86_64.SHA.requirements :=
  X86_64.SHA.equal

def riscv64_equal :=
  And.intro RISCV64.modeled_baseline
    (And.intro @RISCV64.SailPort.symbolic_first_return
      (And.intro @RISCV64.SailPort.native_first_return @RISCV64.SailPort.native_scheduled_noninterference))

end Crypto.SHA256
