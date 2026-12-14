import Proofs.BlsFp2Sqrt.RISCVReadAuthority
import Proofs.BlsFpInverse.RISCVStandardPaired
import Proofs.BlsFpInverse.RISCVStandardPowerGeometry

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 18000 in
theorem inverse_keeps_read {base : Addr} {c : BlsFpInverse.RISCV64.Standard.Invocation base} {t : CPU}
    {events : List (List Access)} (run : BlsFpInverse.RISCV64.Standard.Native c events t) (p : Addr) (n : Nat)
    (readable : c.cpu.mem.canRead p n = true) : t.mem.canRead p n = true := by
  cases run with
  | call head child _ tail =>
    have first := fragment_keeps_read head p n readable
    have forChild : (BlsFpInverse.RISCV64.Standard.powerEntry c.cpu).mem.canRead p n = true := by
      rw [BlsFpInverse.RISCV64.Standard.power_memory]
      exact first
    have promoted := power_keeps_read child p n forChild
    exact fragment_keeps_read tail p n promoted

end Crypto.BlsFp2Sqrt.RISCV64
