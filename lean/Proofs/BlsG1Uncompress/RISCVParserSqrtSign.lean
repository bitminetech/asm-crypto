import Proofs.BlsG1Uncompress.RISCVParserSqrt
import Proofs.BlsG1Uncompress.RISCVSqrtSign

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

theorem sign_input_bytes (w : Crypto.BlsFpNeg.Words) (y : Nat) (value : w.value = y) :
    w.bytes = EthLib.Base.ByteOrder.toLE 48 y := by
  have eq := congrArg (EthLib.Base.ByteOrder.toLE 48) value
  rw [← Crypto.BlsFpNeg.ofLE_words, EthLib.Base.ByteOrder.toLE_ofLE] at eq
  exact eq

theorem finite_parser_sqrt_sign_paired {base : Addr} {s t : CPU} {events : List (List Access)}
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
    (signS : SignStandardResources base s) (signT : SignStandardResources base t)
    (signMember : (Crypto.BlsFpSignBit.Standard.riscvInstructions, signStandardTarget base) ∈ polyChildren)
    (canonicalMember : (Crypto.BlsFpCanonical.Standard.riscvInstructions,
      Crypto.BlsFpSignBit.RISCV64.StandardCall.canonicalBase (signStandardTarget base)) ∈ polyChildren)
    (mulMember : (Crypto.BlsFpMul.Standard.riscvInstructions,
      Crypto.BlsFpCanonical.RISCV64.StandardCall.multiplyBase
        (Crypto.BlsFpSignBit.RISCV64.StandardCall.canonicalBase (signStandardTarget base))) ∈ polyChildren)
    (yS yT : Nat)
    (rootS : Crypto.BlsFpSqrt.reference (EthLib.Base.ByteOrder.ofLE (Crypto.BlsG1Uncompress.rhs decodedS)) = some yS)
    (rootT : Crypto.BlsFpSqrt.reference (EthLib.Base.ByteOrder.ofLE (Crypto.BlsG1Uncompress.rhs decodedT)) = some yT) :
    ∃ seen left right,
      seen.length ≤ events.length + Crypto.BlsFpSqrt.RISCV64.Standard.instructionBound + 26200 ∧ ExtendedReplay base polyChildren scalarChildren s seen left ∧
      ExtendedReplay base polyChildren scalarChildren t seen right ∧
      left.mem.read64 (s.reg 2#5 + 192#64) = Crypto.BlsFpSignBit.reference (EthLib.Base.ByteOrder.toLE 48 yS) ∧
      right.mem.read64 (t.reg 2#5 + 192#64) = Crypto.BlsFpSignBit.reference (EthLib.Base.ByteOrder.toLE 48 yT) ∧
      (readLimbs left.mem (s.reg 2#5 + 48#64)).value = yS ∧
      (readLimbs right.mem (t.reg 2#5 + 48#64)).value = yT ∧
      left.pc = signStandardResume base ∧ right.pc = signStandardResume base ∧
      left.reg 2#5 = s.reg 2#5 ∧ right.reg 2#5 = t.reg 2#5 ∧
      left.reg 18#5 = s.reg 18#5 ∧ right.reg 18#5 = t.reg 18#5 ∧
      left.reg 19#5 = s.reg 19#5 ∧ right.reg 19#5 = t.reg 19#5 ∧
      (readLimbs left.mem (s.reg 2#5)).bytes = decodedS ∧
      (readLimbs right.mem (t.reg 2#5)).bytes = decodedT := by
  have same : (Crypto.BlsFpSqrt.reference (EthLib.Base.ByteOrder.ofLE (Crypto.BlsG1Uncompress.rhs decodedS))).isSome =
      (Crypto.BlsFpSqrt.reference (EthLib.Base.ByteOrder.ofLE (Crypto.BlsG1Uncompress.rhs decodedT))).isSome := by rw [rootS, rootT]; rfl
  obtain ⟨seen, readyS, readyT, seenLen, runS, runT, valueS, valueT, codeS, codeT, pcS, pcT, stackS, stackT, ptrS, ptrT, headS, headT, xS, xT⟩ :=
    finite_parser_sqrt_paired parserMember nestedMember squareMember cubeMember addMember accessS accessT ps pt rs rt
      sameStack goodS goodT imageS imageT entryS entryT squareS squareT cubeS cubeT addS addT sqrtS sqrtT decodedS decodedT refS refT same
  have statusS : readyS.reg 10#5 = 0#64 := by rw [codeS, rootS]; rfl
  have statusT : readyT.reg 10#5 = 0#64 := by rw [codeT, rootT]; rfl
  have valS := valueS yS rootS
  have valT := valueT yT rootT
  have bytesS := sign_input_bytes _ yS valS
  have bytesT := sign_input_bytes _ yT valT
  obtain ⟨events, outS, outT, eventsLen, rs, rt, signOutS, signOutT, yOutS, yOutT, _, _, retS, retT, spS, spT, lastPtrS, lastPtrT, lastHeadS, lastHeadT, frameS, frameT⟩ :=
    sqrt_success_sign_after signMember canonicalMember mulMember runS runT pcS pcT statusS statusT stackS stackT sameStack
      imageS imageT entryS entryT signS signT _ yS _ yT rootS rootT valS valT
  rw [bytesS] at signOutS
  rw [bytesT] at signOutT
  exact ⟨events, outS, outT, (by omega), rs, rt, signOutS, signOutT, yOutS, yOutT, retS, retT, spS, spT, lastPtrS.trans ptrS, lastPtrT.trans ptrT, lastHeadS.trans headS, lastHeadT.trans headT, (congrArg (·.bytes) frameS).trans xS, (congrArg (·.bytes) frameT).trans xT⟩

end Crypto.BlsG1Uncompress.RISCV64
