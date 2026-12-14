import Proofs.BlsFp2Sqrt.RISCVScopedFrame
import Proofs.BlsFp2Sqrt.RISCVPowerCall

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFpPow.RISCV64.Standard (Serial)
open Crypto.Poly1305.RISCV64 (Replay Op)

theorem fragment_keeps_read {image : List (Array UInt8)} {base : Addr} {s t : CPU}
    {code : List Op} {events : List (List Access)} (run : Replay image base s code events t)
    (p : Addr) (n : Nat) (readable : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction run with
  | nil => exact readable
  | @step s _ op _ _ _ _ _ ih => exact ih ((op.memory_grants s p n).2 readable)

private theorem wrapper_keeps_read {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Serial base s events t) (p : Addr) (n : Nat) (readable : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction run with
  | nil => exact readable
  | @step s _ op _ _ _ _ _ _ _ _ ih => exact ih (op.keeps_read s p n readable)

theorem power_keeps_read {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : BlsFpPow.RISCV64.Standard.Native base s events t) (p : Addr) (n : Nat) (readable : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction run with
  | done => exact readable
  | wrapper first _ ih => exact ih (wrapper_keeps_read first p n readable)
  | product _ _ first _ ih => exact ih (fragment_keeps_read first p n readable)

end Crypto.BlsFp2Sqrt.RISCV64
