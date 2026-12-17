import Proofs.BlsG2Uncompress.RISCVRootReplay

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.BlsFpPow.RISCV64.Standard (Serial Native)
open Crypto.BlsFpInverse.RISCV64.Standard (EnclosingFull)
open Crypto.BlsFp2Sqrt.RISCV64 (FullPath)

theorem power_segment_stable (path : Serial base s events t) : Stable s t := by
  induction path with
  | nil => exact .refl _
  | @step s out op off later _ _ _ _ grants _ ih =>
    exact Stable.trans ⟨funext (op.permissions s), op.keeps_read s,
      fun p => op.protected_cell s p grants.permitted⟩ ih

theorem power_stable (path : Native base s events t) : Stable s t := by
  induction path with
  | done => exact .refl _
  | wrapper head _ ih => exact (power_segment_stable head).trans ih
  | product _ _ head _ ih => exact (poly_stable head).trans ih

theorem linked_register_stable (h : Stable s t) (returnPC target : Addr) :
    Stable s {t.put 1#5 returnPC with pc := target} := by
  exact ⟨h.permissions, h.keeps_read, h.readonly_cell⟩

theorem linked_inverse_stable {s t : CPU} (h : Stable s t) :
    Stable s (Crypto.BlsFpInverse.RISCV64.Standard.linkStep t) := by
  unfold Crypto.BlsFpInverse.RISCV64.Standard.linkStep
  exact linked_register_stable h _ _

theorem inverse_stable (path : EnclosingFull (base := base) s events t) : Stable s t := by
  obtain ⟨_, _, _, u, _, _, start, power, last⟩ := path.replay
  have before : Stable s u := poly_stable start
  have after := power_stable power
  exact Stable.trans (Stable.trans (linked_inverse_stable before) after) (poly_stable last)

theorem root_stable (path : FullPath base s events t) : Stable s t := by
  induction path with
  | empty => exact .refl _
  | segment p => exact linked_stable p
  | power p => exact power_stable p
  | inverse p => exact inverse_stable p
  | append _ _ first last => exact first.trans last

#print axioms power_segment_stable
#print axioms power_stable
#print axioms linked_register_stable
#print axioms linked_inverse_stable
#print axioms inverse_stable
#print axioms root_stable

end Crypto.BlsG2Uncompress.RISCV64
