import Proofs.BlsMillerDouble.RISCVGeometry
import Proofs.BlsMiller.Saved
import Proofs.ARM64.ImportedCallerEntry

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.BlsMiller (Partition Extents saves)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords frameMem savedRegister)

theorem partition (s : Crypto.RISCV64.CPU) : Partition (locations s) 816 48 :=
  ⟨geometry s, by decide, by change 768 + 48 ≤ 816; decide⟩

theorem saves_exact (s : Crypto.RISCV64.CPU) :
    saves (locations s) 816 48 = ⟨s.reg 2 - 48#64, 48⟩ := by
  have addr : s.reg 2 - 1200#64 + 1152#64 = s.reg 2 - 48#64 := by bv_omega
  exact congrArg (fun p => Crypto.Baseline.Region.mk p 48) addr

theorem saved_words {s t u : Crypto.RISCV64.CPU} (e : Extents (locations s) 816)
    (cap : Captured s t)
    (same : ∀ p, (saves (locations s) 816 48).Contains p →
      (u.mem).cells p = (t.mem).cells p) (i : Fin 5) :
    u.mem.read64 (s.reg 2 - 48#64 + BitVec.ofNat 64 (8 * i.val)) = s.reg (saved i.val) := by
  have valid := (partition s).valid e
  rw [saves_exact] at valid same
  trans t.mem.read64 (s.reg 2 - 48#64 + BitVec.ofNat 64 (8 * i.val))
  · apply read64_eq_of_cells
    intro j
    apply same
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by
      change 8 * i.val + j.val < 48
      omega)
  rw [cap.memory]
  exact writeWords_word _ _ _ 5 _ i.isLt (by decide)

#print axioms partition
#print axioms saves_exact
#print axioms saved_words

end Crypto.BlsMillerDouble.RISCV64
