import Proofs.BlsG1Uncompress.RISCVFiniteParserReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy)

attribute [local irreducible] execute runCopy

theorem finite_parser_entry_outside (base : Addr) (s : CPU) (access : FiniteCopyAccess s)
    (p : Addr) (outside : ¬(Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 144#64) 6).Contains p) :
    (finiteParserEntered base s).mem.cells p = s.mem.cells p := by
  have mem : (finiteParserEntered base s).mem = (finitePrepared s).mem := by
    simpa only [finiteParserEntered, finiteParserSetup, Crypto.RISCV64.CPU.put] using
      (parser_setup_effect (finitePrepared s)).memory
  let copied := runCopy (execute copySetup s) 6
  have facts := copied_encoding s access.sourceValid access.destValid access.separate
  have ne : p ≠ s.reg 2#5 + 144#64 := by
    intro eq
    apply outside
    rw [eq]
    simpa only [BitVec.add_zero] using
      (Crypto.ARM64.Imported.caller_region_contains_offset _ access.destValid 0 (by change 0 < 48; decide))
  rw [mem]
  change (execute clearFlags copied).mem.cells p = _
  rw [clear_flags_effect, facts.2]
  rw [Crypto.ARM64.Imported.cells_write8_outside _ _ _ _ ne, facts.1]
  exact Crypto.BlsFp12Conjugate.copied_outside _ _ _ _ access.destValid p outside

end Crypto.BlsG1Uncompress.RISCV64
