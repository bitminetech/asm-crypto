import Proofs.BlsFpPow.RISCVStandardActiveCall
import Proofs.BlsFpPow.RISCVStandardPublicBasics

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.RISCV64 (Addr CPU Access)

theorem call_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    (site : Site) {s t : CPU} {d x y : Slot} (left : ProductOperands a site s d x y)
    (right : ProductOperands b site t d x y) (pcS : s.pc = callAddress base site) (pcT : t.pc = callAddress base site) :
    productEvents base site s = productEvents base site t := by
  rw [productEvents, productEvents, pcS, pcT, product_public site same.stack left right]

end Crypto.BlsFpPow.RISCV64.Standard
