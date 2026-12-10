import Proofs.BlsG1Uncompress.RISCVMulSaved
import Proofs.BlsG1Uncompress.RISCVParserAcceptDispatch
import Proofs.BlsG1Uncompress.RISCVSquareStandardCall
import Proofs.BlsG1Uncompress.RISCVSquareStandardResources
import Proofs.BlsG1Uncompress.RISCVSquareInputFrame
import Proofs.BlsG1Uncompress.RISCVSquareReference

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
      seen.length ≤ events.length + 10300 ∧ LinkedReplay base children s seen outS ∧ LinkedReplay base children t seen outT ∧
      encoded (Crypto.BlsFpMul.RISCV64.readLimbs outS.mem (resultRegion (squareStandardEntered base readyS)).base) =
        expected (squareStandardEntered base readyS) ∧
      encoded (Crypto.BlsFpMul.RISCV64.readLimbs outT.mem (resultRegion (squareStandardEntered base readyT)).base) =
        expected (squareStandardEntered base readyT) ∧
      outS.reg 10 = 0 ∧ outT.reg 10 = 0 ∧ outS.pc = squareStandardResume base ∧ outT.pc = squareStandardResume base ∧
      outS.reg 2#5 = s.reg 2#5 ∧ outT.reg 2#5 = t.reg 2#5 ∧
      (Crypto.BlsFpMul.RISCV64.readLimbs outS.mem (outS.reg 2#5)).value < Crypto.BlsFpNeg.modulus ∧
      (Crypto.BlsFpMul.RISCV64.readLimbs outT.mem (outT.reg 2#5)).value < Crypto.BlsFpNeg.modulus ∧
      (∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base s).mem
        (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base s)).base).bytes = some decoded →
        (Crypto.BlsFpMul.RISCV64.readLimbs outS.mem (outS.reg 2#5)).bytes = decoded ∧
        (Crypto.BlsFpMul.RISCV64.readLimbs outS.mem (outS.reg 2#5 + 144#64)).bytes = Crypto.BlsFpMul.referenceBytes decoded decoded) ∧
      (∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base t).mem
        (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base t)).base).bytes = some decoded →
        (Crypto.BlsFpMul.RISCV64.readLimbs outT.mem (outT.reg 2#5)).bytes = decoded ∧
        (Crypto.BlsFpMul.RISCV64.readLimbs outT.mem (outT.reg 2#5 + 144#64)).bytes = Crypto.BlsFpMul.referenceBytes decoded decoded) ∧
      outS.reg 18#5 = s.reg 18#5 ∧ outT.reg 18#5 = t.reg 18#5 ∧
      outS.reg 19#5 = s.reg 19#5 ∧ outT.reg 19#5 = t.reg 19#5 := by
  obtain ⟨a, readyS, readyT, aLen, runS, runT, pcS, pcT, stackS, stackT, sharedSP, boundS, boundT, parsedS, parsedT, ptrS, ptrT, headS, headT⟩ :=
    finite_parser_accept_dispatch_paired parserMember nestedMember accessS accessT ps pt rs rt sameStack goodS goodT imageS imageT entryS entryT
  have placeS := square_standard_resources_after resS runS stackS boundS
  have placeT := square_standard_resources_after resT runT stackT boundT
  obtain ⟨is, es⟩ := runS.keeps_wrapper imageS entryS
  obtain ⟨it, et⟩ := runT.keeps_wrapper imageT entryT
  obtain ⟨b, bLen, preS, preT⟩ := square_standard_entry_trace readyS readyT pcS pcT is it es et
  obtain ⟨c, outS, outT, mulS, mulT, valueS, valueT, statusS, statusT, endS, endT, frameS, frameT, spS, spT, savedS, savedT⟩ :=
    square_standard_paired placeS placeT sharedSP
  change outS.reg 2#5 = readyS.reg 2#5 at spS
  change outT.reg 2#5 = readyT.reg 2#5 at spT
  have xS := square_preserves_input placeS frameS
  have xT := square_preserves_input placeT frameT
  have limitS : (Crypto.BlsFpMul.RISCV64.readLimbs outS.mem (outS.reg 2#5)).value < Crypto.BlsFpNeg.modulus := by
    rw [spS, xS]; exact boundS
  have limitT : (Crypto.BlsFpMul.RISCV64.readLimbs outT.mem (outT.reg 2#5)).value < Crypto.BlsFpNeg.modulus := by
    rw [spT, xT]; exact boundT
  have squareS := square_standard_reference base readyS outS valueS
  have squareT := square_standard_reference base readyT outT valueT
  have finalS : ∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base s).mem
      (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base s)).base).bytes = some decoded →
      (Crypto.BlsFpMul.RISCV64.readLimbs outS.mem (outS.reg 2#5)).bytes = decoded ∧
      (Crypto.BlsFpMul.RISCV64.readLimbs outS.mem (outS.reg 2#5 + 144#64)).bytes = Crypto.BlsFpMul.referenceBytes decoded decoded := by
    intro decoded ref
    rw [spS, xS, parsedS decoded ref, squareS, parsedS decoded ref]
    exact ⟨rfl, rfl⟩
  have finalT : ∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base t).mem
      (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base t)).base).bytes = some decoded →
      (Crypto.BlsFpMul.RISCV64.readLimbs outT.mem (outT.reg 2#5)).bytes = decoded ∧
      (Crypto.BlsFpMul.RISCV64.readLimbs outT.mem (outT.reg 2#5 + 144#64)).bytes = Crypto.BlsFpMul.referenceBytes decoded decoded := by
    intro decoded ref
    rw [spT, xT, parsedT decoded ref, squareT, parsedT decoded ref]
    exact ⟨rfl, rfl⟩
  have keepS18 : outS.reg 18#5 = s.reg 18#5 :=
    (savedS 18#5 (by decide +kernel)).trans ((square_entered_saved base readyS 18#5 (by decide +kernel) (by decide)).trans ptrS)
  have keepT18 : outT.reg 18#5 = t.reg 18#5 :=
    (savedT 18#5 (by decide +kernel)).trans ((square_entered_saved base readyT 18#5 (by decide +kernel) (by decide)).trans ptrT)
  have keepS19 : outS.reg 19#5 = s.reg 19#5 :=
    (savedS 19#5 (by decide +kernel)).trans ((square_entered_saved base readyS 19#5 (by decide +kernel) (by decide)).trans headS)
  have keepT19 : outT.reg 19#5 = t.reg 19#5 :=
    (savedT 19#5 (by decide +kernel)).trans ((square_entered_saved base readyT 19#5 (by decide +kernel) (by decide)).trans headT)
  exact ⟨(a ++ b) ++ c, readyS, readyT, outS, outT, (by simp only [List.length_append]; rw [poly_replay_length mulS]; have mulSize := (by decide : Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length ≤ 5000); omega),
    (runS.append preS.linked).append (child_linked squareMember mulS),
    (runT.append preT.linked).append (child_linked squareMember mulT),
    valueS, valueT, statusS, statusT, endS, endT, spS.trans stackS, spT.trans stackT, limitS, limitT, finalS, finalT, keepS18, keepT18, keepS19, keepT19⟩

end Crypto.BlsG1Uncompress.RISCV64
