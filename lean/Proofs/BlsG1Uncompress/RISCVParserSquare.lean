import Proofs.BlsG1Uncompress.RISCVParserAcceptDispatch
import Proofs.BlsG1Uncompress.RISCVSquareStandardCall
import Proofs.BlsG1Uncompress.RISCVSquareStandardResources

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFpMul.RISCV64.StandardCall (encoded expected resultRegion)

theorem finite_parser_square_paired {base : Addr} {s t : CPU} {events : List (List Access)}
    {children : List (List (Array UInt8) × Addr)}
    (parserMember : (Crypto.BlsFpFromBytes.Standard.riscvInstructions, parserTarget base) ∈ children)
    (nestedMember : (Crypto.BlsFpMul.Standard.riscvInstructions,
      Crypto.BlsFpFromBytes.StandardRISCV64.multiplyBase (parserTarget base)) ∈ children)
    (squareMember : (Crypto.BlsFpMul.Standard.riscvInstructions, squareStandardTarget base) ∈ children)
    (accessS : FiniteCopyAccess s) (accessT : FiniteCopyAccess t)
    (ps : FiniteParserPlacement base s) (pt : FiniteParserPlacement base t)
    (rs : Replay base s events (finiteParserEntered base s))
    (rt : Replay base t events (finiteParserEntered base t))
    (sameStack : s.reg 2#5 = t.reg 2#5)
    (goodS : (parserChild (finite_parser_caller accessS ps rs)).valid)
    (goodT : (parserChild (finite_parser_caller accessT pt rt)).valid)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (resS : SquareStandardResources base s) (resT : SquareStandardResources base t) :
    ∃ seen readyS readyT outS outT,
      LinkedReplay base children s seen outS ∧ LinkedReplay base children t seen outT ∧
      encoded (Crypto.BlsFpMul.RISCV64.readLimbs outS.mem (resultRegion (squareStandardEntered base readyS)).base) =
        expected (squareStandardEntered base readyS) ∧
      encoded (Crypto.BlsFpMul.RISCV64.readLimbs outT.mem (resultRegion (squareStandardEntered base readyT)).base) =
        expected (squareStandardEntered base readyT) ∧
      outS.reg 10 = 0 ∧ outT.reg 10 = 0 ∧ outS.pc = squareStandardResume base ∧ outT.pc = squareStandardResume base := by
  obtain ⟨a, readyS, readyT, runS, runT, pcS, pcT, stackS, stackT, sharedSP, boundS, boundT⟩ :=
    finite_parser_accept_dispatch_paired parserMember nestedMember accessS accessT ps pt rs rt sameStack goodS goodT imageS imageT entryS entryT
  have placeS := square_standard_resources_after resS runS stackS boundS
  have placeT := square_standard_resources_after resT runT stackT boundT
  obtain ⟨is, es⟩ := runS.keeps_wrapper imageS entryS
  obtain ⟨it, et⟩ := runT.keeps_wrapper imageT entryT
  obtain ⟨b, preS, preT⟩ := square_standard_entry_trace readyS readyT pcS pcT is it es et
  obtain ⟨c, outS, outT, mulS, mulT, valueS, valueT, statusS, statusT, endS, endT, _, _, _, _, _, _⟩ :=
    square_standard_paired placeS placeT sharedSP
  exact ⟨(a ++ b) ++ c, readyS, readyT, outS, outT,
    (runS.append preS.linked).append (child_linked squareMember mulS),
    (runT.append preT.linked).append (child_linked squareMember mulT),
    valueS, valueT, statusS, statusT, endS, endT⟩

end Crypto.BlsG1Uncompress.RISCV64
