import Proofs.BlsG1Uncompress.RISCVParserSqrt
import Proofs.BlsG1Uncompress.RISCVSqrtRejectReturn
import Proofs.BlsG1Uncompress.RISCVFiniteReference

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

attribute [local irreducible] finiteParserEntered Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion

theorem finite_parser_sqrt_reject_return {base : Addr} {s t : CPU} {events : List (List Access)}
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
    (addS : AddStandardResources base s) (addT : AddStandardResources base t)
    (sqrtS : SqrtStandardResources base s) (sqrtT : SqrtStandardResources base t)
    (decodedS decodedT : Crypto.BlsFpNeg.FieldElement)
    (refS : Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base s).mem
      (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base s)).base).bytes = some decodedS)
    (refT : Crypto.BlsFpFromBytes.reference (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base t).mem
      (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base t)).base).bytes = some decodedT)
    (badS : Crypto.BlsFpSqrt.reference (EthLib.Base.ByteOrder.ofLE (Crypto.BlsG1Uncompress.rhs decodedS)) = none)
    (badT : Crypto.BlsFpSqrt.reference (EthLib.Base.ByteOrder.ofLE (Crypto.BlsG1Uncompress.rhs decodedT)) = none)
    (inputS inputT : Crypto.BlsFpNeg.FieldElement)
    (compressedS : inputS[0]'(by decide) &&& 0x80 ≠ 0) (compressedT : inputT[0]'(by decide) &&& 0x80 ≠ 0)
    (finiteS : inputS[0]'(by decide) &&& 0x40 = 0) (finiteT : inputT[0]'(by decide) &&& 0x40 = 0)
    (maskedS : (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base s).mem
      (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base s)).base).bytes =
      inputS.set 0 (inputS[0]'(by decide) &&& 0x1f) (by decide))
    (maskedT : (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base t).mem
      (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base t)).base).bytes =
      inputT.set 0 (inputT[0]'(by decide) &&& 0x1f) (by decide))
    (readsS : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 208 slot) .double).permitted s.mem = true)
    (readsT : ∀ slot ∈ frameSlots, (Access.read (t.reg 2#5 + savedOffset 208 slot) .double).permitted t.mem = true) :
    ∃ seen left right,
      seen.length ≤ events.length + Crypto.BlsFpSqrt.RISCV64.Standard.instructionBound + 21100 ∧ ExtendedReplay base polyChildren scalarChildren s seen left ∧
      ExtendedReplay base polyChildren scalarChildren t seen right ∧
      left.reg 10#5 = 10#64 ∧ right.reg 10#5 = 10#64 ∧
      left.reg 2#5 = s.reg 2#5 + 320#64 ∧ right.reg 2#5 = t.reg 2#5 + 320#64 ∧
      (∀ p, (let perm := s.mem.perm p; (perm.w && !perm.x) = false) → left.mem.cells p = s.mem.cells p) ∧
      (∀ p, (let perm := t.mem.perm p; (perm.w && !perm.x) = false) → right.mem.cells p = t.mem.cells p) ∧
      Crypto.BlsG1Uncompress.reference inputS = none ∧ Crypto.BlsG1Uncompress.reference inputT = none ∧
      RestoredSlots (s.reg 2#5) left ∧ RestoredSlots (t.reg 2#5) right := by
  have same : (Crypto.BlsFpSqrt.reference (EthLib.Base.ByteOrder.ofLE (Crypto.BlsG1Uncompress.rhs decodedS))).isSome =
      (Crypto.BlsFpSqrt.reference (EthLib.Base.ByteOrder.ofLE (Crypto.BlsG1Uncompress.rhs decodedT))).isSome := by rw [badS, badT]
  obtain ⟨seen, left, right, seenLen, runS, runT, _, _, codeS, codeT, pcS, pcT, stackS, stackT, _, _, _, _, _, _⟩ :=
    finite_parser_sqrt_paired parserMember nestedMember squareMember cubeMember addMember accessS accessT ps pt rs rt
      sameStack goodS goodT imageS imageT entryS entryT squareS squareT cubeS cubeT addS addT sqrtS sqrtT decodedS decodedT refS refT same
  have statusS : left.reg 10#5 = 10#64 := by rw [codeS, badS]; rfl
  have statusT : right.reg 10#5 = 10#64 := by rw [codeT, badT]; rfl
  obtain ⟨events, outS, outT, eventsLen, pathS, pathT, codeS, codeT, spS, spT, slotsS, slotsT⟩ :=
    sqrt_reject_return_after runS runT pcS pcT statusS statusT stackS stackT sameStack imageS imageT entryS entryT readsS readsT
  have referenceS := finite_input_no_root inputS decodedS compressedS finiteS
    ((congrArg Crypto.BlsFpFromBytes.reference maskedS).symm.trans refS) badS
  have referenceT := finite_input_no_root inputT decodedT compressedT finiteT
    ((congrArg Crypto.BlsFpFromBytes.reference maskedT).symm.trans refT) badT
  exact ⟨events, outS, outT, (by omega), pathS, pathT, codeS, codeT, spS, spT,
    pathS.readonly_cell, pathT.readonly_cell, referenceS, referenceT, slotsS, slotsT⟩

end Crypto.BlsG1Uncompress.RISCV64
