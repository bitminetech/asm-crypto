import Proofs.BlsG2InSubgroup.RISCVPhysical
import Proofs.BlsClearCofactor.RISCVTables

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Addr)
def subgroupPools (base : Addr) (s : CPU) (p : Addr) : Callee → Prop
  | .signed => BlsG2MulNegX.RISCV64.cofactorPools base s p
  | .psi => BlsPsi.RISCV64.cofactorPools base s p
  | .psi2 => BlsPsi2.RISCV64.cofactorPools base s p
  | .add => BlsG2Add.RISCV64.cofactorPools base s p
  | .double => BlsG2Double.RISCV64.cofactorPools base s p
  | .neg => BlsG2Neg.RISCV64.cofactorPools base s p
end Crypto.BlsG2InSubgroup.RISCV64

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Addr)
def subgroupStatic (base : Addr) (s : CPU) (p : Addr) : Callee → Prop
  | .signed => BlsG2MulNegX.RISCV64.cofactorStatic base s p
  | .psi => BlsPsi.RISCV64.cofactorStatic base s p
  | .psi2 => BlsPsi2.RISCV64.cofactorStatic base s p
  | .add => BlsG2Add.RISCV64.cofactorStatic base s p
  | .double => BlsG2Double.RISCV64.cofactorStatic base s p
  | .neg => BlsG2Neg.RISCV64.cofactorStatic base s p
end Crypto.BlsG2InSubgroup.RISCV64

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Addr)
def Tables (base : Addr) (s : CPU) : Callee → Prop
  | .signed => BlsG2MulNegX.RISCV64.CofactorTables base s
  | .psi => BlsPsi.RISCV64.CofactorTables base s
  | .psi2 => BlsPsi2.RISCV64.CofactorTables base s
  | .add => BlsG2Add.RISCV64.CofactorTables base s
  | .double => BlsG2Double.RISCV64.CofactorTables base s
  | .neg => BlsG2Neg.RISCV64.CofactorTables base s
end Crypto.BlsG2InSubgroup.RISCV64
