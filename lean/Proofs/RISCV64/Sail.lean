import Models.RISCV64SailDecodeProof
import Models.RISCV64SailFetch
import Models.RISCV64SailRegistersALU
import Models.RISCV64SailHartRun
import Proofs.RISCV64.Image

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 16384 in
/-- Fetch the linked SHA-256 entry through Sail's physical memory system,
decode it, and execute its compressed stack adjustment on the Sail hart. -/
theorem sha256_sail_entry (m : Machine) (s : CPU) (tick : Nat)
    (hart : ActiveHart m) (bare : BareMachine m) (regs : RegistersAgree m s)
    (ram : RAMAgrees s.mem m) (grants : FetchGrants s.mem m s.pc)
    (loaded : ImageLoaded s.pc s.mem) (aligned : Sail.BitVec.access s.pc 0 = 0#1)
    (misa : m.regs.get? .misa = some 0x800000000014112d) :
    (activeScalar tick).run m =
      .ok (.Step_Execute (.Retire_Success (), 0x7105))
        (writeGpr (setNextPC m (s.pc + 2#64)) 2 (s.reg 2 - 480#64)) := by
  have enabled := run_currentlyEnabled_zca m misa
  have lo := loaded 0 (by decide)
  have hi := loaded 1 (by decide)
  have half : s.mem.read16 s.pc = 0x7105#16 := by
    change s.mem.read8 (s.pc + 0#64) = 0x05#8 at lo
    change s.mem.read8 (s.pc + 1#64) = 0x71#8 at hi
    simp only [Arm64.Memory.read16, hi, lo]
    rfl
  have fetched := fetch_RAM m s.mem s.pc regs.pc aligned enabled bare ram grants
  rw [instructionBits, half] at fetched
  change (fetch ()).run m = .ok (.F_RVC 0x7105) m at fetched
  apply active_compressed m _ s.pc tick 0x7105 (.Make_instruction_C (.C_ADDI16SP 34)) hart regs.pc fetched enabled
    (run_decode_sha256_entry m misa)
  let start := setNextPC m (s.pc + 2#64)
  apply Executes.expanded (.Make_instruction_I (.ITYPE ((-480 : BitVec 12), .Regidx 2, .Regidx 2, .ADDI))) start
  · rfl
  · change (execute_ITYPE (-480#12) (.Regidx 2) (.Regidx 2) .ADDI).run start = _
    have value : ((-480#12).signExtend 64) = -480#64 := by decide
    simpa only [value, BitVec.sub_eq_add_neg] using
      run_ITYPE start s (regs.next (s.pc + 2#64)) 2 2 (-480#12) .ADDI

end Crypto.RISCV64.SailPort
