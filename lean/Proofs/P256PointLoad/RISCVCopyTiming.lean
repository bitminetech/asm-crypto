import Proofs.P256PointLoad.RISCVCopyOne
import Proofs.P256PointLoad.RISCVTrace

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (dataEvents)

theorem copy_public {s t : CPU} (same : PublicAddresses s t) : oneTrace s = oneTrace t := by
  apply observations_public copy_checked same.pc
  rw [copy_events, copy_events, same.constants, same.output]

theorem one_trace_length (s : CPU) : (oneTrace s).length = 8 := by
  rw [oneTrace, Crypto.AES128CTR.RISCV64.observations_length, List.length_map]
  decide +kernel

end Crypto.P256.PointLoad.RISCV64
