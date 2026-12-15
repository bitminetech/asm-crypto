import Proofs.BlsSkToPk.Product
import Proofs.BlsG1Compress.RISCVEqual

namespace Crypto.BlsSkToPk.RISCV64

open Crypto.BlsG1Compress.RISCV64
open Crypto.RISCV64 (CPU)

theorem point_read (s : CPU) : point s = BlsG1Double.readPoint s.mem (s.reg 10#5) := by
  rfl

end Crypto.BlsSkToPk.RISCV64
