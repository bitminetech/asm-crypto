import Proofs.KzgQuotientInDomain.RISCVCapture
import Proofs.KzgBatchInverse.RISCVExit

namespace Crypto.Kzg.QuotientInDomain.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s origin : CPU}

/-- The exit block is byte-for-byte the same status and frame restoration
    sequence used by batch inversion. The larger nested call area is dead here. -/
theorem finish_same : finish = Crypto.Kzg.BatchInverse.RISCV64.restore := by decide +kernel

abbrev zeroed := Crypto.Kzg.BatchInverse.RISCV64.zeroed
def exitState (s : CPU) := execute finish s
abbrev savedMemory := Crypto.Kzg.BatchInverse.RISCV64.savedMemory

def Saved (origin s : CPU) := ∀ p, (layoutAt origin).savedArea.Contains p →
  s.mem.cells p = (savedMemory origin).cells p

theorem save_valid (good : (layoutAt origin).Good) : (layoutAt origin).savedArea.Valid :=
  good.extent _ _ (by change 656 + 112 ≤ 768;decide)

theorem subframe (good : (layoutAt origin).Good) : (Crypto.Kzg.BatchInverse.RISCV64.layoutAt origin).Good := by
  have space := good.room
  change 768 ≤ (origin.reg 2#5).toNat at space
  exact Crypto.Kzg.BatchInverse.RISCV64.stack_good origin (by omega)

theorem Saved.for_exit (h : Saved origin s) (good : (layoutAt origin).Good) :
    Crypto.Kzg.BatchInverse.RISCV64.Saved origin s := by
  intro p hp
  apply h
  rw [good.saved_eq]
  rw [(subframe good).saved_eq] at hp
  exact hp

theorem exit_eq (s : CPU) : exitState s = Crypto.Kzg.BatchInverse.RISCV64.exitState s := by
  rw [exitState,finish_same]
  rfl

theorem exit_effect (h : Saved origin s) (good : (layoutAt origin).Good)
    (sp : s.reg 2#5 = (layoutAt origin).low)
    (align : origin.reg 1#5 &&& ~~~(1#64) = origin.reg 1#5) :
    Crypto.Kzg.BatchInverse.RISCV64.Restored origin (zeroed s) (exitState s) := by
  rw [exit_eq]
  exact Crypto.Kzg.BatchInverse.RISCV64.exit_effect (h.for_exit good) (subframe good) sp align

end Crypto.Kzg.QuotientInDomain.RISCV64
