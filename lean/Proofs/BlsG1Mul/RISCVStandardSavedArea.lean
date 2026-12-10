import Proofs.BlsG1Mul.RISCVStandardWorkspace
import Proofs.BlsG1Mul.RISCVStandardCapturePath

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slices_disjoint)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entryStack (s : CPU) : Region := ⟨s.reg 2#5 - 2048#64, 2048⟩
def savedArea (s : CPU) : Region := ⟨s.reg 2#5 - 112#64, 112⟩

theorem core_slice (s t : CPU) (stack : t.reg 2#5 = s.reg 2#5 - 544#64) :
    activeStack t = slice (entryStack s) 0 1936 := by
  unfold activeStack entryStack slice
  rw [stack]
  congr 1
  bv_omega

theorem saved_slice (s : CPU) : savedArea s = slice (entryStack s) 1936 112 := by
  unfold savedArea entryStack slice
  congr 1
  bv_omega

theorem saved_disjoint_core (s t : CPU) (valid : (entryStack s).Valid)
    (stack : t.reg 2#5 = s.reg 2#5 - 544#64) :
    (activeStack t).Disjoint (savedArea s) := by
  rw [core_slice s t stack, saved_slice]
  exact slices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 2048; decide) (by decide) (by decide)

theorem saved_valid (s : CPU) (valid : (entryStack s).Valid) : (savedArea s).Valid := by
  rw [saved_slice]
  exact slice_valid _ _ _ valid (by change _ ≤ 2048; decide) (by decide)

#print axioms saved_disjoint_core
end Crypto.BlsG1Mul.Standard.RISCV64
