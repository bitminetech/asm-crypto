import Proofs.KzgQuotientInDomain.ARMCapture
import Proofs.KzgBatchInverse.ARMExit

namespace Crypto.Kzg.QuotientInDomain.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s origin : State}

/-- The exit block is byte-for-byte the same status and frame restoration
    sequence used by batch inversion. The larger nested call area is dead here. -/
theorem finish_same : finish = Crypto.Kzg.BatchInverse.ARM64.restore := by decide +kernel

abbrev zeroed := Crypto.Kzg.BatchInverse.ARM64.zeroed
def exitState (s : State) := runDecoded finish s
abbrev savedMemory := Crypto.Kzg.BatchInverse.ARM64.savedMemory

def Saved (origin s : State) := ∀ p, (layoutAt origin).savedArea.Contains p →
  s.mem.cells p = (savedMemory origin).cells p

theorem save_valid (good : (layoutAt origin).Good) : (layoutAt origin).savedArea.Valid :=
  good.extent _ _ (by change 528 + 96 ≤ 624;decide)

theorem subframe (good : (layoutAt origin).Good) : (Crypto.Kzg.BatchInverse.ARM64.layoutAt origin).Good := by
  have space := good.room
  change 624 ≤ (origin.sp).toNat at space
  exact Crypto.Kzg.BatchInverse.ARM64.stack_good origin (by omega)

theorem Saved.for_exit (h : Saved origin s) (good : (layoutAt origin).Good) :
    Crypto.Kzg.BatchInverse.ARM64.Saved origin s := by
  intro p hp
  apply h
  rw [good.saved_eq]
  rw [(subframe good).saved_eq] at hp
  exact hp

theorem exit_eq (s : State) : exitState s = Crypto.Kzg.BatchInverse.ARM64.exitState s := by
  rw [exitState,finish_same]
  rfl

theorem exit_effect (h : Saved origin s) (good : (layoutAt origin).Good)
    (sp : s.sp = (layoutAt origin).low) (align : origin.spAligned = true) (live : s.status = .Running)
    (read : ∀ i : Fin 12, s.mem.canRead (origin.sp-96#64+BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Crypto.Kzg.BatchInverse.ARM64.Returned origin (zeroed s) := by
  exact Crypto.Kzg.BatchInverse.ARM64.exit_effect (h.for_exit good) (subframe good) sp align live read

end Crypto.Kzg.QuotientInDomain.ARM64
