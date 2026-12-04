import Proofs.X25519Invert.RISCV64Program
import Models.RISCV64SailRegistersALU

namespace Crypto.X25519.Invert.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.RISCV64.SailPort (RegisterMachine RegistersAgree run_RTYPE writeGpr)

theorem sail_shift_right (m : RegisterMachine) (s : CPU) (agreement : RegistersAgree m s)
    (dst src count : Reg) :
    (execute_RTYPE (.Regidx count) (.Regidx src) (.Regidx dst) .SRL).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (s.reg src >>> ((s.reg count).setWidth 6).toNat)) :=
  run_RTYPE m s agreement dst src count .SRL

end Crypto.X25519.Invert.RISCV64
