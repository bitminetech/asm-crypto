import Proofs.BlsG1Uncompress.RISCVParserStatusReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem finite_parser_reject_dispatch_paired {base : Addr} {s t : CPU} {es et : List (List Access)}
    {children : List (List (Array UInt8) × Addr)}
    (member : (Crypto.BlsFpFromBytes.Standard.riscvInstructions, parserTarget base) ∈ children)
    (accessS : FiniteCopyAccess s) (accessT : FiniteCopyAccess t)
    (ps : FiniteParserPlacement base s) (pt : FiniteParserPlacement base t)
    (rs : Replay base s es (finiteParserEntered base s))
    (rt : Replay base t et (finiteParserEntered base t))
    (sameFront : es = et) (sameStack : s.reg 2#5 = t.reg 2#5)
    (badS : ¬(parserChild (finite_parser_caller accessS ps rs)).valid)
    (badT : ¬(parserChild (finite_parser_caller accessT pt rt)).valid)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events left right,
      events.length ≤ es.length + 5100 ∧ LinkedReplay base children s events left ∧ LinkedReplay base children t events right ∧
      left.pc = base + 0x1ca#64 ∧ right.pc = base + 0x1ca#64 ∧
      left.reg 2#5 = s.reg 2#5 ∧ right.reg 2#5 = t.reg 2#5 := by
  obtain ⟨childEvents, childS, childT, childEventsLen, cs, ct, statusS, statusT, pcS, pcT, stackS, stackT⟩ :=
    finite_parser_reject_paired accessS accessT ps pt rs rt sameStack badS badT
  have frontS := rs.linked (children := children)
  have frontT := rt.linked (children := children)
  have mixedS := frontS.append (child_linked member cs)
  have mixedT := frontT.append (child_linked member ct)
  obtain ⟨is, gs⟩ := mixedS.keeps_wrapper imageS entryS
  obtain ⟨it, gt⟩ := mixedT.keeps_wrapper imageT entryT
  obtain ⟨branchEvents, branchEventsLen, bs, bt, _⟩ := parser_status_paired childS childT pcS pcT (statusS.trans statusT.symm) is it gs gt
  rw [← sameFront] at mixedT
  exact ⟨es ++ childEvents ++ branchEvents,
    execute [StatusSite.parse.branch] childS, execute [StatusSite.parse.branch] childT, (by simp only [List.length_append]; omega),
    mixedS.append bs.linked, mixedT.append bt.linked,
    parser_status_reject_pc childS pcS statusS, parser_status_reject_pc childT pcT statusT,
    (route_status .parse childS).stack.trans stackS, (route_status .parse childT).stack.trans stackT⟩

end Crypto.BlsG1Uncompress.RISCV64
