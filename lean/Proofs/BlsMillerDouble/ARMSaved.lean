import Proofs.BlsMillerDouble.ARMGeometry
import Proofs.BlsMiller.Saved
import Proofs.ARM64.ImportedCallerEntry

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsMillerDouble.ARM64

open Crypto.BlsMiller (Partition Extents saves)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords frameMem savedRegister)

theorem partition (s : Arm64.State) : Partition (locations s) 864 96 :=
  ⟨geometry s, by decide, by change 768 + 96 ≤ 864; decide⟩

theorem saves_exact (s : Arm64.State) :
    saves (locations s) 864 96 = ⟨s.sp - 96#64, 96⟩ := by
  have addr : s.sp - 1248#64 + 1152#64 = s.sp - 96#64 := by bv_omega
  exact congrArg (fun p => Crypto.Baseline.Region.mk p 96) addr

theorem saved_words {s t u : Arm64.State} (e : Extents (locations s) 864)
    (cap : Captured s t)
    (same : ∀ p, (saves (locations s) 864 96).Contains p →
      (u.mem).cells p = (t.mem).cells p) (i : Fin 12) :
    u.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
  have valid := (partition s).valid e
  rw [saves_exact] at valid same
  trans t.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val))
  · apply read64_eq_of_cells
    intro j
    apply same
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by
      change 8 * i.val + j.val < 96
      omega)
  rw [cap.memory, frameMem]
  exact writeWords_word _ _ _ 12 _ i.isLt (by decide)

#print axioms partition
#print axioms saves_exact
#print axioms saved_words

end Crypto.BlsMillerDouble.ARM64
