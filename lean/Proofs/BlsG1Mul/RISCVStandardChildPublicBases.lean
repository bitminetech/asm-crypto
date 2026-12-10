import Proofs.BlsG1Mul.RISCVStandardChildPublic

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem double_public_bases {baseA baseB : BitVec 64}
    (a : Crypto.BlsG1Double.Standard.RISCV64.Invocation baseA)
    (b : Crypto.BlsG1Double.Standard.RISCV64.Invocation baseB)
    (same : Crypto.BlsG1Double.Standard.RISCV64.SamePublic a.cpu b.cpu)
    {u v : CPU} {es fs : List (List Access)}
    (left : Crypto.BlsG1Double.Standard.RISCV64.Transcript a u es)
    (right : Crypto.BlsG1Double.Standard.RISCV64.Transcript b v fs) : es = fs := by
  have eq : baseA = baseB := a.pc.symm.trans (same.pc.trans b.pc)
  subst baseB
  exact Crypto.BlsG1Double.Standard.RISCV64.transcript_public a b same left right

theorem add_public_bases {baseA baseB : BitVec 64}
    (a : Crypto.BlsG1Add.Standard.RISCV64.Invocation baseA)
    (b : Crypto.BlsG1Add.Standard.RISCV64.Invocation baseB)
    (same : Crypto.BlsG1Add.Standard.RISCV64.SamePublic a.cpu b.cpu)
    {u v : CPU} {es fs : List (List Access)}
    (left : Crypto.BlsG1Add.Standard.RISCV64.Transcript a u es)
    (right : Crypto.BlsG1Add.Standard.RISCV64.Transcript b v fs) : es = fs := by
  have eq : baseA = baseB := a.pc.symm.trans (same.pc.trans b.pc)
  subst baseB
  exact Crypto.BlsG1Add.Standard.RISCV64.serial_public a b same left right

#print axioms double_public_bases
#print axioms add_public_bases
end Crypto.BlsG1Mul.Standard.RISCV64
