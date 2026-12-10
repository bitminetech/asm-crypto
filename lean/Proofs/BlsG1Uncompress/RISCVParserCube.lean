import Proofs.BlsG1Uncompress.RISCVParserSquare
import Proofs.BlsG1Uncompress.RISCVCubeStandardCall
import Proofs.BlsG1Uncompress.RISCVCubeStandardResources
import Proofs.BlsG1Uncompress.RISCVCubeReference
import Proofs.BlsG1Uncompress.RISCVCubeInputFrame

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFpMul.RISCV64.StandardCall (encoded expected resultRegion)

theorem finite_parser_cube_paired {base : Addr} {s t : CPU} {events : List (List Access)}
    {children : List (List (Array UInt8) × Addr)}
    (parserMember : (Crypto.BlsFpFromBytes.Standard.riscvInstructions, parserTarget base) ∈ children)
    (nestedMember : (Crypto.BlsFpMul.Standard.riscvInstructions,
      Crypto.BlsFpFromBytes.StandardRISCV64.multiplyBase (parserTarget base)) ∈ children)
    (squareMember : (Crypto.BlsFpMul.Standard.riscvInstructions, squareStandardTarget base) ∈ children)
    (cubeMember : (Crypto.BlsFpMul.Standard.riscvInstructions, cubeStandardTarget base) ∈ children)
    (accessS : FiniteCopyAccess s) (accessT : FiniteCopyAccess t)
    (ps : FiniteParserPlacement base s) (pt : FiniteParserPlacement base t)
    (rs : Replay base s events (finiteParserEntered base s))
    (rt : Replay base t events (finiteParserEntered base t))
    (sameStack : s.reg 2#5 = t.reg 2#5)
    (goodS : (parserChild (finite_parser_caller accessS ps rs)).valid)
    (goodT : (parserChild (finite_parser_caller accessT pt rt)).valid)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (squareS : SquareStandardResources base s) (squareT : SquareStandardResources base t)
    (cubeS : CubeStandardResources base s) (cubeT : CubeStandardResources base t) :
    ∃ seen readyS readyT outS outT,
      seen.length ≤ events.length + 15500 ∧ LinkedReplay base children s seen outS ∧ LinkedReplay base children t seen outT ∧
      encoded (Crypto.BlsFpMul.RISCV64.readLimbs outS.mem (resultRegion (cubeStandardEntered base readyS)).base) =
        expected (cubeStandardEntered base readyS) ∧
      encoded (Crypto.BlsFpMul.RISCV64.readLimbs outT.mem (resultRegion (cubeStandardEntered base readyT)).base) =
        expected (cubeStandardEntered base readyT) ∧
      outS.reg 10 = 0 ∧ outT.reg 10 = 0 ∧ outS.pc = cubeStandardResume base ∧ outT.pc = cubeStandardResume base ∧
      outS.reg 2#5 = s.reg 2#5 ∧ outT.reg 2#5 = t.reg 2#5 ∧
      (Crypto.BlsFpMul.RISCV64.readLimbs outS.mem (outS.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus ∧
      (Crypto.BlsFpMul.RISCV64.readLimbs outT.mem (outT.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus ∧
      (∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base s).mem
        (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base s)).base).bytes = some decoded →
        (Crypto.BlsFpMul.RISCV64.readLimbs outS.mem (outS.reg 2#5)).bytes = decoded ∧
        (Crypto.BlsFpMul.RISCV64.readLimbs outS.mem (outS.reg 2#5 + 48#64)).bytes =
          Crypto.BlsFpMul.referenceBytes (Crypto.BlsFpMul.referenceBytes decoded decoded) decoded) ∧
      (∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base t).mem
        (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base t)).base).bytes = some decoded →
        (Crypto.BlsFpMul.RISCV64.readLimbs outT.mem (outT.reg 2#5)).bytes = decoded ∧
        (Crypto.BlsFpMul.RISCV64.readLimbs outT.mem (outT.reg 2#5 + 48#64)).bytes =
          Crypto.BlsFpMul.referenceBytes (Crypto.BlsFpMul.referenceBytes decoded decoded) decoded) ∧
      outS.reg 18#5 = s.reg 18#5 ∧ outT.reg 18#5 = t.reg 18#5 ∧
      outS.reg 19#5 = s.reg 19#5 ∧ outT.reg 19#5 = t.reg 19#5 := by
  obtain ⟨a, _, _, readyS, readyT, aLen, runS, runT, _, _, _, _, pcS, pcT, spS, spT, boundS, boundT, squareValueS, squareValueT, ptrS, ptrT, headS, headT⟩ :=
    finite_parser_square_paired parserMember nestedMember squareMember accessS accessT ps pt rs rt sameStack goodS goodT imageS imageT entryS entryT squareS squareT
  have placeS := cube_standard_resources_after cubeS runS spS boundS
  have placeT := cube_standard_resources_after cubeT runT spT boundT
  obtain ⟨is, es⟩ := runS.keeps_wrapper imageS entryS
  obtain ⟨it, et⟩ := runT.keeps_wrapper imageT entryT
  have posS : readyS.pc = base + 0x110#64 := by simpa [squareStandardResume] using pcS
  have posT : readyT.pc = base + 0x110#64 := by simpa [squareStandardResume] using pcT
  obtain ⟨b, bLen, preS, preT⟩ := cube_standard_entry_trace readyS readyT posS posT is it es et
  have sharedSP : readyS.reg 2#5 = readyT.reg 2#5 := spS.trans (sameStack.trans spT.symm)
  obtain ⟨c, outS, outT, mulS, mulT, valueS, valueT, statusS, statusT, endS, endT, frameS, frameT, stackS, stackT, savedS, savedT⟩ :=
    cube_standard_paired placeS placeT sharedSP
  change outS.reg 2#5 = readyS.reg 2#5 at stackS
  change outT.reg 2#5 = readyT.reg 2#5 at stackT
  have xS := cube_preserves_right placeS frameS
  have xT := cube_preserves_right placeT frameT
  have sqS := cube_preserves_left placeS frameS
  have sqT := cube_preserves_left placeT frameT
  have resultS := cube_standard_reference base readyS outS valueS
  have resultT := cube_standard_reference base readyT outT valueT
  have cubeBoundS : (Crypto.BlsFpMul.RISCV64.readLimbs outS.mem (outS.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus := by
    rw [stackS]; exact cube_standard_bound base readyS outS valueS
  have cubeBoundT : (Crypto.BlsFpMul.RISCV64.readLimbs outT.mem (outT.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus := by
    rw [stackT]; exact cube_standard_bound base readyT outT valueT
  have finalS : ∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base s).mem
      (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base s)).base).bytes = some decoded →
      (Crypto.BlsFpMul.RISCV64.readLimbs outS.mem (outS.reg 2#5)).bytes = decoded ∧
      (Crypto.BlsFpMul.RISCV64.readLimbs outS.mem (outS.reg 2#5 + 48#64)).bytes =
        Crypto.BlsFpMul.referenceBytes (Crypto.BlsFpMul.referenceBytes decoded decoded) decoded := by
    intro decoded ref
    have facts := squareValueS decoded ref
    rw [stackS, xS, facts.1, resultS, facts.2, facts.1]
    exact ⟨rfl, rfl⟩
  have finalT : ∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base t).mem
      (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base t)).base).bytes = some decoded →
      (Crypto.BlsFpMul.RISCV64.readLimbs outT.mem (outT.reg 2#5)).bytes = decoded ∧
      (Crypto.BlsFpMul.RISCV64.readLimbs outT.mem (outT.reg 2#5 + 48#64)).bytes =
        Crypto.BlsFpMul.referenceBytes (Crypto.BlsFpMul.referenceBytes decoded decoded) decoded := by
    intro decoded ref
    have facts := squareValueT decoded ref
    rw [stackT, xT, facts.1, resultT, facts.2, facts.1]
    exact ⟨rfl, rfl⟩
  have keepS18 : outS.reg 18#5 = s.reg 18#5 :=
    (savedS 18#5 (by decide +kernel)).trans ((cube_entered_saved base readyS 18#5 (by decide +kernel) (by decide)).trans ptrS)
  have keepT18 : outT.reg 18#5 = t.reg 18#5 :=
    (savedT 18#5 (by decide +kernel)).trans ((cube_entered_saved base readyT 18#5 (by decide +kernel) (by decide)).trans ptrT)
  have keepS19 : outS.reg 19#5 = s.reg 19#5 :=
    (savedS 19#5 (by decide +kernel)).trans ((cube_entered_saved base readyS 19#5 (by decide +kernel) (by decide)).trans headS)
  have keepT19 : outT.reg 19#5 = t.reg 19#5 :=
    (savedT 19#5 (by decide +kernel)).trans ((cube_entered_saved base readyT 19#5 (by decide +kernel) (by decide)).trans headT)
  exact ⟨(a ++ b) ++ c, readyS, readyT, outS, outT, (by simp only [List.length_append]; rw [poly_replay_length mulS]; have mulSize := (by decide : Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length ≤ 5000); omega),
    (runS.append preS.linked).append (child_linked cubeMember mulS),
    (runT.append preT.linked).append (child_linked cubeMember mulT),
    valueS, valueT, statusS, statusT, endS, endT, stackS.trans spS, stackT.trans spT, cubeBoundS, cubeBoundT, finalS, finalT, keepS18, keepT18, keepS19, keepT19⟩

end Crypto.BlsG1Uncompress.RISCV64
