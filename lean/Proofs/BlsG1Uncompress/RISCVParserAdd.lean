import Proofs.BlsG1Uncompress.RISCVParserCube
import Proofs.BlsG1Uncompress.RISCVAddStandardCall
import Proofs.BlsG1Uncompress.RISCVAddStandardResources
import Proofs.BlsG1Uncompress.RISCVStandardMixedReplay
import Proofs.BlsG1Uncompress.RISCVAddReference

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFpAdd.RISCV64.Standard (fullCode)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.AES128CTR.RISCV64 (runDecoded)

theorem finite_parser_add_paired {base : Addr} {s t : CPU} {events : List (List Access)}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (parserMember : (Crypto.BlsFpFromBytes.Standard.riscvInstructions, parserTarget base) ∈ polyChildren)
    (nestedMember : (Crypto.BlsFpMul.Standard.riscvInstructions,
      Crypto.BlsFpFromBytes.StandardRISCV64.multiplyBase (parserTarget base)) ∈ polyChildren)
    (squareMember : (Crypto.BlsFpMul.Standard.riscvInstructions, squareStandardTarget base) ∈ polyChildren)
    (cubeMember : (Crypto.BlsFpMul.Standard.riscvInstructions, cubeStandardTarget base) ∈ polyChildren)
    (addMember : (Crypto.BlsFpAdd.StandardImage.riscvInstructions, addStandardTarget base) ∈ scalarChildren)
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
    (cubeS : CubeStandardResources base s) (cubeT : CubeStandardResources base t)
    (addS : AddStandardResources base s) (addT : AddStandardResources base t) :
    ∃ seen readyS readyT,
      seen.length ≤ events.length + 20700 ∧ StandardMixedReplay base polyChildren scalarChildren s seen (runDecoded fullCode (addStandardEntered base readyS)) ∧
      StandardMixedReplay base polyChildren scalarChildren t seen (runDecoded fullCode (addStandardEntered base readyT)) ∧
      (runDecoded fullCode (addStandardEntered base readyS)).reg 10#5 = 0#64 ∧
      (runDecoded fullCode (addStandardEntered base readyT)).reg 10#5 = 0#64 ∧
      (runDecoded fullCode (addStandardEntered base readyS)).pc = addStandardResume base &&& 18446744073709551614#64 ∧
      (runDecoded fullCode (addStandardEntered base readyT)).pc = addStandardResume base &&& 18446744073709551614#64 ∧
      (runDecoded fullCode (addStandardEntered base readyS)).reg 2#5 = s.reg 2#5 ∧
      (runDecoded fullCode (addStandardEntered base readyT)).reg 2#5 = t.reg 2#5 ∧
      (∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base s).mem
        (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base s)).base).bytes = some decoded →
        (readLimbs (runDecoded fullCode (addStandardEntered base readyS)).mem (s.reg 2#5 + 144#64)).value =
          Crypto.BlsFpAdd.ethlibReference (Crypto.BlsFpMul.referenceBytes (Crypto.BlsFpMul.referenceBytes decoded decoded) decoded)
            (readLimbs readyS.mem (base + BitVec.ofNat 64 riscvFourDelta)).bytes) ∧
      (∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base t).mem
        (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base t)).base).bytes = some decoded →
        (readLimbs (runDecoded fullCode (addStandardEntered base readyT)).mem (t.reg 2#5 + 144#64)).value =
          Crypto.BlsFpAdd.ethlibReference (Crypto.BlsFpMul.referenceBytes (Crypto.BlsFpMul.referenceBytes decoded decoded) decoded)
            (readLimbs readyT.mem (base + BitVec.ofNat 64 riscvFourDelta)).bytes) ∧
      (readLimbs (runDecoded fullCode (addStandardEntered base readyS)).mem (s.reg 2#5 + 144#64)).value < Crypto.BlsFpNeg.modulus ∧
      (readLimbs (runDecoded fullCode (addStandardEntered base readyT)).mem (t.reg 2#5 + 144#64)).value < Crypto.BlsFpNeg.modulus ∧
      (∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base s).mem
        (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base s)).base).bytes = some decoded →
        (readLimbs (runDecoded fullCode (addStandardEntered base readyS)).mem (s.reg 2#5 + 144#64)).bytes = Crypto.BlsG1Uncompress.rhs decoded) ∧
      (∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base t).mem
        (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base t)).base).bytes = some decoded →
        (readLimbs (runDecoded fullCode (addStandardEntered base readyT)).mem (t.reg 2#5 + 144#64)).bytes = Crypto.BlsG1Uncompress.rhs decoded) ∧
      (runDecoded fullCode (addStandardEntered base readyS)).reg 18#5 = s.reg 18#5 ∧
      (runDecoded fullCode (addStandardEntered base readyT)).reg 18#5 = t.reg 18#5 ∧
      (runDecoded fullCode (addStandardEntered base readyS)).reg 19#5 = s.reg 19#5 ∧
      (runDecoded fullCode (addStandardEntered base readyT)).reg 19#5 = t.reg 19#5 ∧
      (∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base s).mem
        (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base s)).base).bytes = some decoded →
        (readLimbs (runDecoded fullCode (addStandardEntered base readyS)).mem (s.reg 2#5)).bytes = decoded) ∧
      (∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base t).mem
        (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base t)).base).bytes = some decoded →
        (readLimbs (runDecoded fullCode (addStandardEntered base readyT)).mem (t.reg 2#5)).bytes = decoded) := by
  obtain ⟨a, _, _, readyS, readyT, aLen, runS, runT, _, _, _, _, pcS, pcT, spS, spT, boundS, boundT, cubeValueS, cubeValueT, ptrS, ptrT, headS, headT⟩ :=
    finite_parser_cube_paired parserMember nestedMember squareMember cubeMember accessS accessT ps pt rs rt sameStack goodS goodT imageS imageT entryS entryT squareS squareT cubeS cubeT
  have posS : readyS.pc = base + 0x11a#64 := by simpa [cubeStandardResume] using pcS
  have posT : readyT.pc = base + 0x11a#64 := by simpa [cubeStandardResume] using pcT
  have placeS := add_standard_resources_after addS runS posS spS boundS
  have placeT := add_standard_resources_after addT runT posT spT boundT
  obtain ⟨is, es⟩ := runS.keeps_wrapper imageS entryS
  obtain ⟨it, et⟩ := runT.keeps_wrapper imageT entryT
  obtain ⟨b, bLen, preS, preT⟩ := add_standard_entry_trace readyS readyT posS posT is it es et
  have sharedSP : readyS.reg 2#5 = readyT.reg 2#5 := spS.trans (sameStack.trans spT.symm)
  obtain ⟨c, cLen, childS, childT, valueS, valueT, statusS, statusT, returnS, returnT, stackS, stackT⟩ :=
    add_standard_paired placeS placeT sharedSP
  have regsS := add_standard_entered base readyS posS
  have regsT := add_standard_entered base readyT posT
  have finalS : ∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base s).mem
      (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base s)).base).bytes = some decoded →
      (readLimbs (runDecoded fullCode (addStandardEntered base readyS)).mem (s.reg 2#5 + 144#64)).value =
        Crypto.BlsFpAdd.ethlibReference (Crypto.BlsFpMul.referenceBytes (Crypto.BlsFpMul.referenceBytes decoded decoded) decoded)
          (readLimbs readyS.mem (base + BitVec.ofNat 64 riscvFourDelta)).bytes := by
    intro decoded ref
    have cube := (cubeValueS decoded ref).2
    change (readLimbs readyS.mem (readyS.reg 2#5 + 48#64)).bytes = _ at cube
    rw [regsS.2.2.2.2.2.1, cube, spS] at valueS
    exact valueS
  have finalT : ∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base t).mem
      (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base t)).base).bytes = some decoded →
      (readLimbs (runDecoded fullCode (addStandardEntered base readyT)).mem (t.reg 2#5 + 144#64)).value =
        Crypto.BlsFpAdd.ethlibReference (Crypto.BlsFpMul.referenceBytes (Crypto.BlsFpMul.referenceBytes decoded decoded) decoded)
          (readLimbs readyT.mem (base + BitVec.ofNat 64 riscvFourDelta)).bytes := by
    intro decoded ref
    have cube := (cubeValueT decoded ref).2
    change (readLimbs readyT.mem (readyT.reg 2#5 + 48#64)).bytes = _ at cube
    rw [regsT.2.2.2.2.2.1, cube, spT] at valueT
    exact valueT
  have reducedS : (readLimbs (runDecoded fullCode (addStandardEntered base readyS)).mem (s.reg 2#5 + 144#64)).value < Crypto.BlsFpNeg.modulus := by
    have val := valueS
    rw [regsS.2.2.2.2.2.1, spS] at val
    rw [val]
    exact add_ethlib_canonical _ _ (by simpa only [Crypto.BlsFpNeg.ofLE_words, spS] using placeS.leftBound)
      (by simpa only [Crypto.BlsFpNeg.ofLE_words] using placeS.rightBound)
  have reducedT : (readLimbs (runDecoded fullCode (addStandardEntered base readyT)).mem (t.reg 2#5 + 144#64)).value < Crypto.BlsFpNeg.modulus := by
    have val := valueT
    rw [regsT.2.2.2.2.2.1, spT] at val
    rw [val]
    exact add_ethlib_canonical _ _ (by simpa only [Crypto.BlsFpNeg.ofLE_words, spT] using placeT.leftBound)
      (by simpa only [Crypto.BlsFpNeg.ofLE_words] using placeT.rightBound)
  have pathS : StandardMixedReplay base polyChildren scalarChildren s ((a ++ b) ++ c) (runDecoded fullCode (addStandardEntered base readyS)) := by
    simpa only [List.append_nil] using StandardMixedReplay.poly (runS.append preS.linked)
      (StandardMixedReplay.scalar addMember childS (StandardMixedReplay.nil _))
  have pathT : StandardMixedReplay base polyChildren scalarChildren t ((a ++ b) ++ c) (runDecoded fullCode (addStandardEntered base readyT)) := by
    simpa only [List.append_nil] using StandardMixedReplay.poly (runT.append preT.linked)
      (StandardMixedReplay.scalar addMember childT (StandardMixedReplay.nil _))
  have rhsS : ∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base s).mem
      (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base s)).base).bytes = some decoded →
      (readLimbs (runDecoded fullCode (addStandardEntered base readyS)).mem (s.reg 2#5 + 144#64)).bytes = Crypto.BlsG1Uncompress.rhs decoded := by
    intro decoded ref
    have value := finalS decoded ref
    rw [add_reference_rhs decoded _ placeS.fourValue] at value
    have bytes := congrArg (EthLib.Base.ByteOrder.toLE 48) value
    rw [← Crypto.BlsFpNeg.ofLE_words, EthLib.Base.ByteOrder.toLE_ofLE, EthLib.Base.ByteOrder.toLE_ofLE] at bytes
    exact bytes
  have rhsT : ∀ decoded, Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base t).mem
      (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base t)).base).bytes = some decoded →
      (readLimbs (runDecoded fullCode (addStandardEntered base readyT)).mem (t.reg 2#5 + 144#64)).bytes = Crypto.BlsG1Uncompress.rhs decoded := by
    intro decoded ref
    have value := finalT decoded ref
    rw [add_reference_rhs decoded _ placeT.fourValue] at value
    have bytes := congrArg (EthLib.Base.ByteOrder.toLE 48) value
    rw [← Crypto.BlsFpNeg.ofLE_words, EthLib.Base.ByteOrder.toLE_ofLE, EthLib.Base.ByteOrder.toLE_ofLE] at bytes
    exact bytes
  have keepS18 : (runDecoded fullCode (addStandardEntered base readyS)).reg 18#5 = s.reg 18#5 :=
    (standard_add_saved _ 18#5 (by decide)).trans ((add_entered_saved base readyS 18#5 (by decide +kernel) (by decide)).trans ptrS)
  have keepT18 : (runDecoded fullCode (addStandardEntered base readyT)).reg 18#5 = t.reg 18#5 :=
    (standard_add_saved _ 18#5 (by decide)).trans ((add_entered_saved base readyT 18#5 (by decide +kernel) (by decide)).trans ptrT)
  have keepS19 : (runDecoded fullCode (addStandardEntered base readyS)).reg 19#5 = s.reg 19#5 :=
    (standard_add_saved _ 19#5 (by decide)).trans ((add_entered_saved base readyS 19#5 (by decide +kernel) (by decide)).trans headS)
  have keepT19 : (runDecoded fullCode (addStandardEntered base readyT)).reg 19#5 = t.reg 19#5 :=
    (standard_add_saved _ 19#5 (by decide)).trans ((add_entered_saved base readyT 19#5 (by decide +kernel) (by decide)).trans headT)
  have xS := add_standard_preserves_x placeS
  have xT := add_standard_preserves_x placeT
  rw [spS] at xS
  rw [spT] at xT
  have finalXS := fun decoded ref => (congrArg (·.bytes) xS).trans (by simpa only [spS] using (cubeValueS decoded ref).1)
  have finalXT := fun decoded ref => (congrArg (·.bytes) xT).trans (by simpa only [spT] using (cubeValueT decoded ref).1)
  exact ⟨_, readyS, readyT, (by simp only [List.length_append]; omega), pathS, pathT, statusS, statusT, returnS, returnT,
    stackS.trans spS, stackT.trans spT, finalS, finalT, reducedS, reducedT, rhsS, rhsT, keepS18, keepT18, keepS19, keepT19, finalXS, finalXT⟩

end Crypto.BlsG1Uncompress.RISCV64
