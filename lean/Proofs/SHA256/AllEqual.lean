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

def arm64_sha_equal :=
  And.intro @ARM64.SHA.native_typed_first_return
    (And.intro @ARM64.SHA.native_serial_noninterference
      (And.intro @ARM64.SHA.native_borrowed_scheduled_framed
        (And.intro @ARM64.SHA.native_scheduled_noninterference
          (And.intro @ARM64.SHA.native_schedule_authorized @ARM64.SHA.report_race_free))))

def x86_64_sha_equal :=
  And.intro @X86_64.SHA.native_typed_first_return
    (And.intro @X86_64.SHA.native_observed_trace_eq
      (And.intro @X86_64.SHA.native_scheduled_first_return
        (And.intro @X86_64.SHA.native_scheduled_noninterference @X86_64.SHA.report_race_free)))

def riscv64_equal :=
  And.intro RISCV64.modeled_baseline
    (And.intro @RISCV64.SailPort.symbolic_first_return
      (And.intro @RISCV64.SailPort.native_first_return @RISCV64.SailPort.native_scheduled_noninterference))

end Crypto.SHA256
