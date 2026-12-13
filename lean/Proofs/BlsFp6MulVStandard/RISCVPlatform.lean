import Proofs.BlsFp6MulVStandard.RISCVPath

namespace Crypto.BlsFp6MulVStandard.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_keeps_register run_append)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop)
open Crypto.BlsFp6MulV.RISCV64 (Phase runCopy)
open Crypto.Poly1305.RISCV64 (callerLeave)

set_option maxRecDepth 16000

private theorem branch_preserves (s : CPU) (r : Reg) (held : r = 3#5 ∨ r = 4#5) :
    (child s).reg r = s.reg r := by
  rcases held with rfl | rfl
  · rw [child_reg s 3#5 (by decide), entered]
    apply run_keeps_register; decide +kernel
  · rw [child_reg s 4#5 (by decide), entered]
    apply run_keeps_register; decide +kernel

private theorem setup_preserves (kind : Phase) (s : CPU) (r : Reg)
    (held : r = 3#5 ∨ r = 4#5 ∨ r = 10#5) :
    (runDecoded kind.setup s).reg r = s.reg r := by
  apply run_keeps_register
  cases kind <;> rcases held with rfl | rfl | rfl <;> decide +kernel

private theorem copy_preserves (s : CPU) (r : Reg) (held : r = 3#5 ∨ r = 4#5 ∨ r = 10#5) (n : Nat) :
    (runCopy s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have one : (runDecoded copyLoop (runCopy s n)).reg r = (runCopy s n).reg r := by
      apply run_keeps_register
      rcases held with rfl | rfl | rfl <;> decide +kernel
    exact one.trans ih

private theorem phase_preserves (kind : Phase) (s : CPU) (r : Reg)
    (held : r = 3#5 ∨ r = 4#5 ∨ r = 10#5) :
    (kind.run s).reg r = s.reg r := by
  exact (copy_preserves _ r held 12).trans (setup_preserves kind s r held)

private theorem wrapper_preserves (s : CPU) (r : Reg)
    (held : r = 3#5 ∨ r = 4#5 ∨ r = 10#5) : (complete s).reg r = (afterChild s).reg r := by
  have leave : (runDecoded ((callerLeave 96).map Op.core) (afterCopy s)).reg r = (afterCopy s).reg r := by
    apply run_keeps_register
    rcases held with rfl | rfl | rfl <;> decide +kernel
  exact (leave.trans (phase_preserves .low _ r held)).trans
    ((phase_preserves .middle _ r held).trans (phase_preserves .high _ r held))

theorem return_status (s : CPU) (r : Run s) : (complete s).reg 10#5 = 0#64 :=
  (wrapper_preserves s 10#5 (.inr (.inr rfl))).trans r.child.status

theorem preserved_registers (s : CPU) (r : Run s) (g : Reg)
    (held : g = 3#5 ∨ g = 4#5) : (complete s).reg g = s.reg g := by
  have child : (afterChild s).reg g = (child s).reg g := r.child.registers g (by
    rcases held with rfl | rfl <;> decide)
  exact (wrapper_preserves s g (held.elim Or.inl (fun h => .inr (.inl h)))).trans
    (child.trans (branch_preserves s g held))

#print axioms return_status
#print axioms preserved_registers

end Crypto.BlsFp6MulVStandard.RISCV64
