import Proofs.X25519Invert.RISCV64PublicBoundary
import Proofs.KzgFk20.RISCVPadFinish
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

structure PermittedPad (c : Pad) : Prop extends c.Rights where
  alignedRead : ∀ j, j < 6 → (c.source j).toNat % 8 = 0
  alignedWrite : ∀ j, j < 18 → (c.target j).toNat % 8 = 0

theorem AtWord.copy_allowed (h : AtWord o c s i j off) (p : PermittedPad c)
    (axis : i = 0 ∨ i = 6) (hj : j < 6) : DataGrants copyX s := by
  apply copyX_grants
  · rw [h.mem,h.src (by omega)];exact p.toRights.afterRead _ _ hj
  · rw [h.src (by omega)];exact p.alignedRead _ hj
  · rw [h.mem,h.dst];exact p.toRights.afterWrite _ _ (by omega)
  · rw [h.dst];exact p.alignedWrite _ (by omega)

theorem AtWord.clear_allowed (h : AtWord o c s 12 j off) (p : PermittedPad c)
    (hj : j < 6) : DataGrants zeroZ s := by
  apply zeroZ_grants
  · rw [h.mem,h.dst];exact p.toRights.afterWrite _ _ (by omega)
  · rw [h.dst];exact p.alignedWrite _ (by omega)

end Crypto.Kzg.Fk20.RISCV64
