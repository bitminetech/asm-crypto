import Proofs.BlsG1Uncompress.RISCVExtendedFrame
import Proofs.BlsG1Uncompress.RISCVSqrtStatusReplay

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem sqrt_dispatch_after {base : Addr} {s t readyS readyT : CPU} {seen : List (List Access)}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (runS : ExtendedReplay base polyChildren scalarChildren s seen readyS)
    (runT : ExtendedReplay base polyChildren scalarChildren t seen readyT)
    (pcS : readyS.pc = sqrtStandardResume base) (pcT : readyT.pc = sqrtStandardResume base)
    (status : readyS.reg 10#5 = readyT.reg 10#5)
    (stackS : readyS.reg 2#5 = s.reg 2#5) (stackT : readyT.reg 2#5 = t.reg 2#5)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events left right,
      events.length ≤ seen.length + 100 ∧ ExtendedReplay base polyChildren scalarChildren s events left ∧
      ExtendedReplay base polyChildren scalarChildren t events right ∧
      (readyS.reg 10#5 = 10#64 → left.pc = base + 0x1ca#64 ∧ right.pc = base + 0x1ca#64) ∧
      (readyS.reg 10#5 = 0#64 → left.pc = base + 0x134#64 ∧ right.pc = base + 0x134#64) ∧
      left.reg 2#5 = s.reg 2#5 ∧ right.reg 2#5 = t.reg 2#5 ∧
      left.mem = readyS.mem ∧ right.mem = readyT.mem ∧
      left.reg 18#5 = readyS.reg 18#5 ∧ right.reg 18#5 = readyT.reg 18#5 ∧
      left.reg 19#5 = readyS.reg 19#5 ∧ right.reg 19#5 = readyT.reg 19#5 := by
  obtain ⟨is, es⟩ := runS.keeps_wrapper imageS entryS
  obtain ⟨it, et⟩ := runT.keeps_wrapper imageT entryT
  obtain ⟨a, aLen, branchS, branchT, _⟩ := sqrt_status_paired readyS readyT pcS pcT status is it es et
  let left := execute [StatusSite.sqrt.branch] readyS
  let right := execute [StatusSite.sqrt.branch] readyT
  have tailS : ExtendedReplay base polyChildren scalarChildren readyS a left := by
    simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly branchS.linked (StandardMixedReplay.nil _)) (ExtendedReplay.nil _)
  have tailT : ExtendedReplay base polyChildren scalarChildren readyT a right := by
    simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly branchT.linked (StandardMixedReplay.nil _)) (ExtendedReplay.nil _)
  refine ⟨seen ++ a, left, right, (by simp only [List.length_append]; omega), runS.append tailS, runT.append tailT, ?_, ?_,
    (route_status .sqrt readyS).stack.trans stackS, (route_status .sqrt readyT).stack.trans stackT,
    (route_status .sqrt readyS).memory, (route_status .sqrt readyT).memory,
    (route_status .sqrt readyS).output, (route_status .sqrt readyT).output,
    (route_status .sqrt readyS).header, (route_status .sqrt readyT).header⟩
  · intro bad
    exact ⟨sqrt_status_reject_pc readyS pcS bad, sqrt_status_reject_pc readyT pcT (status.symm.trans bad)⟩
  · intro good
    exact ⟨sqrt_status_accept_pc readyS pcS good, sqrt_status_accept_pc readyT pcT (status.symm.trans good)⟩

end Crypto.BlsG1Uncompress.RISCV64
