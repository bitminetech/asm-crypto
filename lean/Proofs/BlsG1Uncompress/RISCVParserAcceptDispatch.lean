import Proofs.BlsG1Uncompress.RISCVParserStatusReplay
import Proofs.BlsG1Uncompress.RISCVFiniteParserAcceptPair
import Proofs.BlsG1Uncompress.RISCVParserAcceptBound
import Proofs.BlsG1Uncompress.RISCVParserSaved

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem finite_parser_accept_dispatch_paired {base : Addr} {s t : CPU} {events : List (List Access)}
    {children : List (List (Array UInt8) × Addr)}
    (parserMember : (Crypto.BlsFpFromBytes.Standard.riscvInstructions, parserTarget base) ∈ children)
    (mulMember : (Crypto.BlsFpMul.Standard.riscvInstructions,
      Crypto.BlsFpFromBytes.StandardRISCV64.multiplyBase (parserTarget base)) ∈ children)
    (accessS : FiniteCopyAccess s) (accessT : FiniteCopyAccess t)
    (ps : FiniteParserPlacement base s) (pt : FiniteParserPlacement base t)
    (rs : Replay base s events (finiteParserEntered base s))
    (rt : Replay base t events (finiteParserEntered base t))
    (sameStack : s.reg 2#5 = t.reg 2#5)
    (goodS : (parserChild (finite_parser_caller accessS ps rs)).valid)
    (goodT : (parserChild (finite_parser_caller accessT pt rt)).valid)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ seen left right,
      seen.length ≤ events.length + 5100 ∧ LinkedReplay base children s seen left ∧ LinkedReplay base children t seen right ∧
      left.pc = base + 0x106#64 ∧ right.pc = base + 0x106#64 ∧
      left.reg 2#5 = s.reg 2#5 ∧ right.reg 2#5 = t.reg 2#5 ∧ left.reg 2#5 = right.reg 2#5 ∧
      (Crypto.BlsFpMul.RISCV64.readLimbs left.mem (left.reg 2#5)).value < Crypto.BlsFpNeg.modulus ∧
      (Crypto.BlsFpMul.RISCV64.readLimbs right.mem (right.reg 2#5)).value < Crypto.BlsFpNeg.modulus ∧
      (∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base s).mem
        (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base s)).base).bytes = some decoded →
        (Crypto.BlsFpMul.RISCV64.readLimbs left.mem (left.reg 2#5)).bytes = decoded) ∧
      (∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base t).mem
        (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base t)).base).bytes = some decoded →
        (Crypto.BlsFpMul.RISCV64.readLimbs right.mem (right.reg 2#5)).bytes = decoded) ∧
      left.reg 18#5 = s.reg 18#5 ∧ right.reg 18#5 = t.reg 18#5 ∧
      left.reg 19#5 = s.reg 19#5 ∧ right.reg 19#5 = t.reg 19#5 := by
  obtain ⟨a, b, d, x, y, z, firstS, secondS, outS, firstT, secondT, outT,
    p1, p2, p3, q1, q2, q3, traces, statusS, statusT, pcS, pcT, seenS, seenT⟩ :=
      finite_parser_accept_paired accessS accessT ps pt rs rt sameStack goodS goodT
  have frontS := (((rs.linked (children := children)).append (child_linked parserMember p1)).append
    (child_linked mulMember p2)).append (child_linked parserMember p3)
  have frontT := (((rt.linked (children := children)).append (child_linked parserMember q1)).append
    (child_linked mulMember q2)).append (child_linked parserMember q3)
  obtain ⟨is, gs⟩ := frontS.keeps_wrapper imageS entryS
  obtain ⟨it, gt⟩ := frontT.keeps_wrapper imageT entryT
  obtain ⟨branchEvents, branchEventsLen, bs, bt, _⟩ := parser_status_paired outS outT pcS pcT (statusS.trans statusT.symm) is it gs gt
  have equalEvents : ((events ++ a) ++ b) ++ d = ((events ++ x) ++ y) ++ z := by
    simpa only [List.append_assoc] using congrArg (events ++ ·) traces
  rw [← equalEvents] at frontT
  have stackS := (parser_accept_return (finite_parser_caller accessS ps rs) goodS seenS).2.2
  have stackT := (parser_accept_return (finite_parser_caller accessT pt rt) goodT seenT).2.2
  have regsS := finite_parser_registers base s accessS
  have regsT := finite_parser_registers base t accessT
  have leftStack : (execute [StatusSite.parse.branch] outS).reg 2#5 = s.reg 2#5 :=
    (route_status .parse outS).stack.trans (stackS.trans regsS.2.2.1)
  have rightStack : (execute [StatusSite.parse.branch] outT).reg 2#5 = t.reg 2#5 :=
    (route_status .parse outT).stack.trans (stackT.trans regsT.2.2.1)
  have sharedStack : (execute [StatusSite.parse.branch] outS).reg 2#5 = (execute [StatusSite.parse.branch] outT).reg 2#5 := by
    rw [(route_status .parse outS).stack, (route_status .parse outT).stack, stackS, stackT, regsS.2.2.1, regsT.2.2.1, sameStack]
  have boundS := finite_parser_accept_square_bound accessS ps rs goodS seenS
  have boundT := finite_parser_accept_square_bound accessT pt rt goodT seenT
  have valueS : ∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base s).mem
      (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base s)).base).bytes = some decoded →
      (Crypto.BlsFpMul.RISCV64.readLimbs (execute [StatusSite.parse.branch] outS).mem
        ((execute [StatusSite.parse.branch] outS).reg 2#5)).bytes = decoded := by
    intro decoded ref
    have result := parser_accept_output (finite_parser_caller accessS ps rs) goodS seenS decoded ref
    change (Crypto.BlsFpMul.RISCV64.readLimbs outS.mem ((finiteParserEntered base s).reg 11#5)).bytes = decoded at result
    rw [(route_status .parse outS).memory, leftStack, ← regsS.2.1]
    exact result
  have valueT : ∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base t).mem
      (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base t)).base).bytes = some decoded →
      (Crypto.BlsFpMul.RISCV64.readLimbs (execute [StatusSite.parse.branch] outT).mem
        ((execute [StatusSite.parse.branch] outT).reg 2#5)).bytes = decoded := by
    intro decoded ref
    have result := parser_accept_output (finite_parser_caller accessT pt rt) goodT seenT decoded ref
    change (Crypto.BlsFpMul.RISCV64.readLimbs outT.mem ((finiteParserEntered base t).reg 11#5)).bytes = decoded at result
    rw [(route_status .parse outT).memory, rightStack, ← regsT.2.1]
    exact result
  have savedS := parser_accept_saved (finite_parser_caller accessS ps rs) goodS seenS
  have savedT := parser_accept_saved (finite_parser_caller accessT pt rt) goodT seenT
  have ptrS : outS.reg 18#5 = s.reg 18#5 := by
    have h := savedS (3 : Fin 13)
    simpa [Crypto.BlsFpCanonical.RISCV64.savedReg, Crypto.BlsFpCanonical.RISCV64.saved, finite_parser_output_pointer] using h
  have ptrT : outT.reg 18#5 = t.reg 18#5 := by
    have h := savedT (3 : Fin 13)
    simpa [Crypto.BlsFpCanonical.RISCV64.savedReg, Crypto.BlsFpCanonical.RISCV64.saved, finite_parser_output_pointer] using h
  have headS : outS.reg 19#5 = s.reg 19#5 := by
    have h := savedS (4 : Fin 13)
    simpa [Crypto.BlsFpCanonical.RISCV64.savedReg, Crypto.BlsFpCanonical.RISCV64.saved, finite_parser_header] using h
  have headT : outT.reg 19#5 = t.reg 19#5 := by
    have h := savedT (4 : Fin 13)
    simpa [Crypto.BlsFpCanonical.RISCV64.savedReg, Crypto.BlsFpCanonical.RISCV64.saved, finite_parser_header] using h
  have prefixSize : a.length + b.length + d.length ≤ 5000 := by
    rw [poly_replay_length p1, poly_replay_length p2, poly_replay_length p3]
    decide
  exact ⟨((events ++ a) ++ b) ++ d ++ branchEvents,
    execute [StatusSite.parse.branch] outS, execute [StatusSite.parse.branch] outT, by simp only [List.length_append]; omega,
    frontS.append bs.linked, frontT.append bt.linked,
    parser_status_accept_pc outS pcS statusS, parser_status_accept_pc outT pcT statusT, leftStack, rightStack, sharedStack, boundS, boundT, valueS, valueT,
    (route_status .parse outS).output.trans ptrS, (route_status .parse outT).output.trans ptrT,
    (route_status .parse outS).header.trans headS, (route_status .parse outT).header.trans headT⟩

end Crypto.BlsG1Uncompress.RISCV64
