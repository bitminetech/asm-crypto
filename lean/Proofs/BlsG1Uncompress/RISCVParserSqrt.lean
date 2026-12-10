import Proofs.BlsG1Uncompress.RISCVParserAdd
import Proofs.BlsG1Uncompress.RISCVSqrtAfterMixed

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFpAdd.RISCV64.Standard (fullCode)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsFpSqrt.RISCV64.Standard (inputValue outputArea accepted)

attribute [local irreducible] runDecoded sqrtStandardEntered Crypto.BlsFp2Sgn0.RISCV64.execute

theorem finite_parser_sqrt_paired {base : Addr} {s t : CPU} {events : List (List Access)}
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
    (acceptSame : (Crypto.BlsFpSqrt.reference (EthLib.Base.ByteOrder.ofLE (Crypto.BlsG1Uncompress.rhs decodedS))).isSome =
      (Crypto.BlsFpSqrt.reference (EthLib.Base.ByteOrder.ofLE (Crypto.BlsG1Uncompress.rhs decodedT))).isSome) :
    ∃ seen outS outT,
      seen.length ≤ events.length + Crypto.BlsFpSqrt.RISCV64.Standard.instructionBound + 20900 ∧ ExtendedReplay base polyChildren scalarChildren s seen outS ∧
      ExtendedReplay base polyChildren scalarChildren t seen outT ∧
      (∀ n, Crypto.BlsFpSqrt.reference (EthLib.Base.ByteOrder.ofLE (Crypto.BlsG1Uncompress.rhs decodedS)) = some n →
        (readLimbs outS.mem (s.reg 2#5 + 48#64)).value = n) ∧
      (∀ n, Crypto.BlsFpSqrt.reference (EthLib.Base.ByteOrder.ofLE (Crypto.BlsG1Uncompress.rhs decodedT)) = some n →
        (readLimbs outT.mem (t.reg 2#5 + 48#64)).value = n) ∧
      outS.reg 10#5 = BitVec.ofNat 64 (Crypto.BlsFpSqrt.status (Crypto.BlsFpSqrt.reference (EthLib.Base.ByteOrder.ofLE (Crypto.BlsG1Uncompress.rhs decodedS)))) ∧
      outT.reg 10#5 = BitVec.ofNat 64 (Crypto.BlsFpSqrt.status (Crypto.BlsFpSqrt.reference (EthLib.Base.ByteOrder.ofLE (Crypto.BlsG1Uncompress.rhs decodedT)))) ∧
      outS.pc = sqrtStandardResume base ∧ outT.pc = sqrtStandardResume base ∧
      outS.reg 2#5 = s.reg 2#5 ∧ outT.reg 2#5 = t.reg 2#5 ∧
      outS.reg 18#5 = s.reg 18#5 ∧ outT.reg 18#5 = t.reg 18#5 ∧
      outS.reg 19#5 = s.reg 19#5 ∧ outT.reg 19#5 = t.reg 19#5 ∧
      (readLimbs outS.mem (s.reg 2#5)).bytes = decodedS ∧
      (readLimbs outT.mem (t.reg 2#5)).bytes = decodedT := by
  obtain ⟨seen, readyS, readyT, seenLen, runS, runT, _, _, pcS, pcT, spS, spT, _, _, boundS, boundT, rhsS, rhsT, ptrS, ptrT, headS, headT, xS, xT⟩ :=
    finite_parser_add_paired parserMember nestedMember squareMember cubeMember addMember accessS accessT ps pt rs rt
      sameStack goodS goodT imageS imageT entryS entryT squareS squareT cubeS cubeT addS addT
  let left := runDecoded fullCode (addStandardEntered base readyS)
  let right := runDecoded fullCode (addStandardEntered base readyT)
  have align : (addStandardResume base).toNat % 2 = 0 := by
    have h := sqrtS.returnAligned
    simp only [addStandardResume, sqrtStandardResume, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
    omega
  have ret := Crypto.HMACSHA256.RISCV64.aligned_link (addStandardResume base) align
  have ret' : addStandardResume base &&& 18446744073709551614#64 = addStandardResume base := by simpa using ret
  have leftSP : left.reg 2#5 = s.reg 2#5 := spS
  have rightSP : right.reg 2#5 = t.reg 2#5 := spT
  have posS : left.pc = base + 0x12a#64 := by rw [pcS, ret']; rfl
  have posT : right.pc = base + 0x12a#64 := by rw [pcT, ret']; rfl
  have regsS := sqrt_standard_entered base left
  have regsT := sqrt_standard_entered base right
  have inS : inputValue (sqrtStandardEntered base left) = EthLib.Base.ByteOrder.ofLE (Crypto.BlsG1Uncompress.rhs decodedS) := by
    simp only [inputValue, Crypto.BlsFpSqrt.RISCV64.Standard.inputArea, regsS.2.2.2.1, regsS.2.2.2.2.2, leftSP]
    have bytes := rhsS decodedS refS
    change (readLimbs left.mem (s.reg 2#5 + 144#64)).bytes = _ at bytes
    rw [← Crypto.BlsFpNeg.ofLE_words, bytes]
  have inT : inputValue (sqrtStandardEntered base right) = EthLib.Base.ByteOrder.ofLE (Crypto.BlsG1Uncompress.rhs decodedT) := by
    simp only [inputValue, Crypto.BlsFpSqrt.RISCV64.Standard.inputArea, regsT.2.2.2.1, regsT.2.2.2.2.2, rightSP]
    have bytes := rhsT decodedT refT
    change (readLimbs right.mem (t.reg 2#5 + 144#64)).bytes = _ at bytes
    rw [← Crypto.BlsFpNeg.ofLE_words, bytes]
  have coupled : accepted (sqrtStandardEntered base left) = accepted (sqrtStandardEntered base right) := by
    simpa only [accepted, inS, inT] using acceptSame
  have bs : (readLimbs left.mem (left.reg 2#5 + 144#64)).value < Crypto.BlsFpNeg.modulus := by
    rw [leftSP]
    exact boundS
  have bt : (readLimbs right.mem (right.reg 2#5 + 144#64)).value < Crypto.BlsFpNeg.modulus := by
    rw [rightSP]
    exact boundT
  obtain ⟨events, outS, outT, eventsLen, pathS, pathT, valueS, valueT, _, _, codeS, codeT, retS, retT, finalS, finalT, finalPtrS, finalPtrT, finalHeadS, finalHeadT, frameS, frameT⟩ :=
    sqrt_after_mixed runS runT posS posT imageS imageT entryS entryT spS spT sameStack sqrtS sqrtT bs bt coupled
  have outputS : (outputArea (sqrtStandardEntered base left)).base = s.reg 2#5 + 48#64 := by
    change (sqrtStandardEntered base left).reg 11#5 = _
    rw [regsS.2.2.2.2.1, leftSP]
  have outputT : (outputArea (sqrtStandardEntered base right)).base = t.reg 2#5 + 48#64 := by
    change (sqrtStandardEntered base right).reg 11#5 = _
    rw [regsT.2.2.2.2.1, rightSP]
  rw [inS, outputS] at valueS
  rw [inT, outputT] at valueT
  rw [inS] at codeS
  rw [inT] at codeT
  have resultXS := (congrArg (·.bytes) frameS).trans (xS decodedS refS)
  have resultXT := (congrArg (·.bytes) frameT).trans (xT decodedT refT)
  exact ⟨events, outS, outT, (by omega), pathS, pathT, valueS, valueT, codeS, codeT, retS, retT, finalS, finalT, finalPtrS.trans ptrS, finalPtrT.trans ptrT, finalHeadS.trans headS, finalHeadT.trans headT, resultXS, resultXT⟩

end Crypto.BlsG1Uncompress.RISCV64
