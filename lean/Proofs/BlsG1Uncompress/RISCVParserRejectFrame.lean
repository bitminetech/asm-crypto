import Proofs.BlsG1Uncompress.RISCVParserRejectReturn
import Proofs.BlsG1Uncompress.RISCVFiniteParserFrame

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

/-- A parser-rejected finite input returns with the full outside-working memory frame. -/
theorem finite_parser_reject_frame {base : Addr} {s : CPU} {events : List (List Access)}
    {children : List (List (Array UInt8) × Addr)}
    (member : (Crypto.BlsFpFromBytes.Standard.riscvInstructions, parserTarget base) ∈ children)
    (access : FiniteCopyAccess s) (placement : FiniteParserPlacement base s)
    (run : Replay base s events (finiteParserEntered base s))
    (bad : ¬(parserChild (finite_parser_caller access placement run)).valid)
    (compressed : (Crypto.BlsFpNeg.ARM64.readWords s.mem (s.reg 9#5)).bytes[0] &&& 0x80 ≠ 0)
    (finite : (Crypto.BlsFpNeg.ARM64.readWords s.mem (s.reg 9#5)).bytes[0] &&& 0x40 = 0)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (stackUpper : (s.reg 2#5).toNat + 320 ≤ 2^64)
    (reads : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 208 slot) .double).permitted s.mem = true) :
    ∃ seen out, LinkedReplay base children s seen out ∧ out.reg 10#5 = 10#64 ∧
      out.pc = s.mem.read64 (s.reg 2#5 + 208#64) &&& ~~~(1#64) ∧
      out.reg 2#5 = s.reg 2#5 + 320#64 ∧
      (∀ p, ¬(finiteParserWorking s).Contains p → out.mem.cells p = s.mem.cells p) ∧
      Crypto.BlsG1Uncompress.reference (Crypto.BlsFpNeg.ARM64.readWords s.mem (s.reg 9#5)).bytes = none := by
  let caller := finite_parser_caller access placement run
  let child := parserChild caller
  obtain ⟨childEvents, afterChild, childRun, seenChild, frameChild, reference⟩ :=
    finite_parser_reject access placement run bad compressed finite
  have childRet := parser_reject_return caller seenChild
  have regs := finite_parser_registers base s access
  have childPC : afterChild.pc = parserResume base := childRet.2.1.trans regs.2.2.2.1
  have childStack : afterChild.reg 2#5 = s.reg 2#5 := childRet.2.2.trans regs.2.2.1
  have mixed := run.linked.append (child_linked (base := base) member childRun)
  obtain ⟨i, g⟩ := mixed.keeps_wrapper image entry
  obtain ⟨branchEvents, branchEventsLen, branch, _, _⟩ := parser_status_paired afterChild afterChild childPC childPC rfl i i g g
  let beforeReturn := execute [StatusSite.parse.branch] afterChild
  have branchPC : beforeReturn.pc = base + 0x1ca#64 := parser_status_reject_pc afterChild childPC childRet.1
  have branchStack : beforeReturn.reg 2#5 = s.reg 2#5 := (route_status .parse afterChild).stack.trans childStack
  have throughBranch := mixed.append branch.linked
  obtain ⟨ii, gg⟩ := throughBranch.keeps_wrapper image entry
  have readsAfter : ∀ slot ∈ frameSlots, (Access.read (beforeReturn.reg 2#5 + savedOffset 208 slot) .double).permitted beforeReturn.mem = true := by
    intro slot hit
    rw [branchStack]
    exact throughBranch.keeps_access _ (reads slot hit)
  have leave := finish_linked false beforeReturn (by simpa [finishOffset] using branchPC) ii gg readsAfter
  have working := finite_parser_working base s access placement.room placement.upper
  have frame (p : Addr) (outside : ¬(finiteParserWorking s).Contains p) :
      (returned false beforeReturn).mem.cells p = s.mem.cells p := by
    have childOutside : ¬(Crypto.BlsFpFromBytes.StandardRISCV64.scope (parserTarget base) child.cpu).exclusive p := by
      intro hit
      change (Crypto.BlsFpFromBytes.StandardRISCV64.outputRegion child.cpu).Contains p ∨
        (Crypto.BlsFpFromBytes.StandardRISCV64.stackRegion child.cpu).Contains p at hit
      rcases hit with out | stack
      · apply outside
        apply working.2.2.1
        simpa only [child, parserChild, parser_output_region_view] using out
      · apply outside
        apply working.2.2.2
        simpa only [child, parserChild, parser_stack_region_view] using stack
    have copyOutside : ¬(Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 144#64) 6).Contains p := by
      intro hit
      apply outside
      apply working.2.1
      simpa only [Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion, regs.1,
        Crypto.BlsFp12Conjugate.copiedRegion] using hit
    rw [(returned_effect false beforeReturn).2.2, (route_status .parse afterChild).memory,
      frameChild p childOutside, finite_parser_entry_outside base s access p copyOutside]
  have savedOutside (j : Fin 8) : ¬(finiteParserWorking s).Contains
      (s.reg 2#5 + 208#64 + BitVec.ofNat 64 j.val) := by
    have room := placement.room
    have sub : (s.reg 2#5 - 240#64).toNat = (s.reg 2#5).toNat - 240 :=
      Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub 240 room
    have add : (s.reg 2#5 + 208#64 + BitVec.ofNat 64 j.val).toNat = (s.reg 2#5).toNat + 208 + j.val := by
      rw [BitVec.toNat_add, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]
      have bound := j.isLt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [finiteParserWorking, Crypto.Baseline.Region.Contains, sub, add]
    have bound := j.isLt
    omega
  have preservedWord : (returned false beforeReturn).mem.read64 (s.reg 2#5 + 208#64) =
      s.mem.read64 (s.reg 2#5 + 208#64) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    exact frame _ (savedOutside j)
  have returnPC : (returned false beforeReturn).pc = s.mem.read64 (s.reg 2#5 + 208#64) &&& ~~~(1#64) := by
    rw [returned_address, branchStack]
    rw [← preservedWord, (returned_effect false beforeReturn).2.2]
  exact ⟨events ++ childEvents ++ branchEvents ++ _, returned false beforeReturn,
    throughBranch.append leave.linked, (returned_effect false beforeReturn).1, returnPC,
    (returned_effect false beforeReturn).2.1.trans (congrArg (· + 320#64) branchStack), frame, reference⟩

end Crypto.BlsG1Uncompress.RISCV64
