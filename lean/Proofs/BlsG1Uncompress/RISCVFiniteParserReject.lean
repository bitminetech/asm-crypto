import Proofs.BlsG1Uncompress.RISCVFiniteParserPlacement
import Proofs.BlsG1Uncompress.RISCVFiniteParserReference
import Proofs.BlsG1Uncompress.RISCVParserStandardRestore

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view)

/-- Lift the parser rejection from its restricted proof view to the real caller state. -/
theorem finite_parser_reject {base : Addr} {s : CPU} {frontEvents : List (List Access)}
    (access : FiniteCopyAccess s) (placement : FiniteParserPlacement base s)
    (run : Replay base s frontEvents (finiteParserEntered base s))
    (bad : ¬(parserChild (finite_parser_caller access placement run)).valid)
    (compressed : (Crypto.BlsFpNeg.ARM64.readWords s.mem (s.reg 9#5)).bytes[0] &&& 0x80 ≠ 0)
    (finite : (Crypto.BlsFpNeg.ARM64.readWords s.mem (s.reg 9#5)).bytes[0] &&& 0x40 = 0) :
    ∃ events out,
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions (parserTarget base)
        (finiteParserEntered base s) Crypto.BlsFpFromBytes.StandardRISCV64.rejectProgram events out ∧
      Crypto.BlsFpFromBytes.StandardRISCV64.rejection (parserChild (finite_parser_caller access placement run)).cpu =
        view (Crypto.BlsFpFromBytes.StandardRISCV64.scope (parserTarget base)
          (parserChild (finite_parser_caller access placement run)).cpu) out ∧
      (∀ p, ¬(Crypto.BlsFpFromBytes.StandardRISCV64.scope (parserTarget base)
        (parserChild (finite_parser_caller access placement run)).cpu).exclusive p →
          out.mem.cells p = (finiteParserEntered base s).mem.cells p) ∧
      Crypto.BlsG1Uncompress.reference (Crypto.BlsFpNeg.ARM64.readWords s.mem (s.reg 9#5)).bytes = none := by
  let caller := finite_parser_caller access placement run
  obtain ⟨events, out, path, seen, frame⟩ :=
    standard_parser_reject_restore (parserChild caller) (parserChild_seen caller) bad
  exact ⟨events, out, path, seen, frame, parser_child_rejection_ethlib base s access caller bad compressed finite⟩


theorem parser_reject_return {base : Addr} {actual out : CPU}
    (h : StandardParserCaller base actual)
    (seen : Crypto.BlsFpFromBytes.StandardRISCV64.rejection (parserChild h).cpu =
      view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base (parserChild h).cpu) out) :
    out.reg 10#5 = 10#64 ∧ out.pc = actual.reg 1#5 ∧ out.reg 2#5 = actual.reg 2#5 := by
  have result := Crypto.BlsFpFromBytes.StandardRISCV64.reject_effect (parserChild h)
  have status := congrArg (fun u : CPU => u.reg 10#5) seen
  have pc := congrArg (fun u : CPU => u.pc) seen
  have stack := congrArg (fun u : CPU => u.reg 2#5) seen
  simp only [Crypto.BlsFp6Mul.RISCV64.view_register, Crypto.BlsFp6Mul.RISCV64.view_pc] at status pc stack
  have inputReg (r : Crypto.RISCV64.Reg) : (parserChild h).cpu.reg r = actual.reg r := by
    exact Crypto.BlsFp6Mul.RISCV64.view_register _ _ _
  exact ⟨status.symm.trans result.status, pc.symm.trans (result.pc.trans (inputReg _)),
    stack.symm.trans (result.stack.trans (inputReg _))⟩


theorem parser_reject_output_unchanged {base : Addr} {actual out : CPU}
    (h : StandardParserCaller base actual)
    (seen : Crypto.BlsFpFromBytes.StandardRISCV64.rejection (parserChild h).cpu =
      view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base (parserChild h).cpu) out)
    (p : Addr) (inside : (Crypto.BlsFpFromBytes.StandardRISCV64.outputRegion actual).Contains p) :
    out.mem.read8 p = actual.mem.read8 p := by
  have childInside : (Crypto.BlsFpFromBytes.StandardRISCV64.outputRegion (parserChild h).cpu).Contains p := by
    simpa only [parserChild, parser_output_region_view] using inside
  have preserve := Crypto.BlsFpFromBytes.StandardRISCV64.reject_no_output_write (parserChild h) p childInside
  have observed := congrArg (fun u : CPU => u.mem.read8 p) seen
  have same := Crypto.ARM64.Imported.read8_of_cell p preserve
  simpa only [parserChild, Crypto.BlsFp6Mul.RISCV64.view_mem,
    Crypto.BlsFp6Mul.RISCV64.restricted_read8] using observed.symm.trans same

end Crypto.BlsG1Uncompress.RISCV64
