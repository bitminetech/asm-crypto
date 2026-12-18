import Proofs.BlsHashToG2Point.RISCVResume
import Proofs.BlsHashToG2Point.Access
import Proofs.BlsG2Uncompress.RISCVRootStable

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsG2Uncompress.RISCV64 (Stable poly_stable linked_stable power_stable linked_register_stable)

variable {l : Layout} {base : Addr} {sc : BorrowScope} {s t start : CPU} {e : List (List Access)}

theorem convert_stable (run : BlsFpFromBytes64.RISCV64.Path start s e t) : Stable s t := by
  induction run with
  | nil => exact .refl _
  | segment _ p _ ih => exact (linked_stable p).trans ih

theorem add_stable (run : BlsG2Add.RISCV64.Path start s e t) : Stable s t := by
  induction run with
  | nil => exact .refl _
  | segment _ p _ ih => exact (linked_stable p).trans ih

theorem inverse_stable {c : BlsFpInverse.RISCV64.Standard.Invocation base}
    (run : BlsFpInverse.RISCV64.Standard.Native c e t) : Stable c.cpu t := by
  cases run with
  | call enter power _ exit =>
    have first := poly_stable enter
    have linked : Stable c.cpu (BlsFpInverse.RISCV64.Standard.powerEntry c.cpu) :=
      linked_register_stable first (c.cpu.pc + 50#64) (BlsFpInverse.RISCV64.Standard.powAt c.cpu.pc)
    exact (linked.trans (power_stable power)).trans (poly_stable exit)

theorem quadratic_stable {c : BlsFp2Inverse.RISCV64.Invocation base}
    (run : BlsFp2Inverse.RISCV64.Native c s e t) : Stable s t := by
  induction run with
  | empty => exact .refl _
  | segment _ _ p => exact linked_stable p
  | inverse _ _ p => exact inverse_stable p
  | append _ _ x y => exact x.trans y

theorem iso_stable {c : BlsIsoMapG2.RISCV64.Invocation base}
    (run : BlsIsoMapG2.RISCV64.Native c s e t) : Stable s t := by
  induction run with
  | nil => exact .refl _
  | segment _ _ p => exact linked_stable p
  | inverse _ _ _ _ p => exact quadratic_stable p
  | append _ _ x y => exact x.trans y

theorem Route.stable (path : Route l base sc s e t) : Stable s t := by
  cases path with
  | convert _ r => exact convert_stable r.path
  | map _ r => exact r.path.stable
  | iso _ r => exact iso_stable r.path
  | add _ r => exact add_stable r.path

theorem Route.retained (path : Route l base sc s e t) : Retained s.mem t.mem :=
  ⟨path.stable.permissions,path.stable.keeps_read⟩

#print axioms convert_stable
#print axioms add_stable
#print axioms inverse_stable
#print axioms quadratic_stable
#print axioms iso_stable
#print axioms Route.stable
#print axioms Route.retained

end Crypto.BlsHashToG2Point.RISCV64.Stages
