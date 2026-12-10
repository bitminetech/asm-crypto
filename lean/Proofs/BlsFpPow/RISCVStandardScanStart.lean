import Proofs.BlsFpPow.RISCVStandardTableLoop
import Proofs.BlsFpPow.RISCVStandardExponent

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute examine examine_effect exponentAddress)

open Crypto.RISCV64 (Addr CPU)

structure Evaluated {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  frame : CallerFrame c s
  pc : s.pc = base + 396#64
  value : (slotWords c.cpu s 0).value = tableValue c c.exponentWords.value

set_option maxRecDepth 16000 in
theorem scan_started {base : Addr} (c : Invocation base) {s : CPU} (table : TableAt c s 16) (images : Images base s) :
    Serial base s [scanInit.accesses s] (scanInit.step s) ∧ CallerFrame c (scanInit.step s) ∧
      (scanInit.step s).pc = base + 156#64 ∧ (scanInit.step s).reg 19 = BitVec.ofNat 64 95 := by
  have atScan : s.pc = base + BitVec.ofNat 64 152 := by simpa using table.pc
  have entry := scan_init_path c atScan images.wrapper images.wrapPlacement
  let start := scanInit.step s
  have startPC : start.pc = base + 156#64 := by
    rw [scan_init_fetch.pc, atScan, BitVec.add_assoc]
    rfl
  have counter : start.reg 19 = BitVec.ofNat 64 95 := by
    change ((s.advance 4).put 19#5 (s.reg 0#5 + 95#64)).reg 19#5 = _
    have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
    rw [Crypto.RISCV64.reg_put, if_neg (by decide : (19#5 : Crypto.RISCV64.Reg) ≠ 0), if_pos rfl, zero, BitVec.zero_add]
  have frame := table.frame.pure (by
    change ((s.advance 4).put 19#5 (s.reg 0#5 + 95#64)).reg 2#5 = _
    simp [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance])
    (by
      change ((s.advance 4).put 19#5 (s.reg 0#5 + 95#64)).reg 9#5 = _
      simp [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance])
    (by
      change ((s.advance 4).put 19#5 (s.reg 0#5 + 95#64)).reg 18#5 = _
      simp [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance])
    (scan_init_fetch.memory s)
  exact ⟨entry, frame, startPC, counter⟩

end Crypto.BlsFpPow.RISCV64.Standard
