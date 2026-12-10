import Proofs.BlsG1Uncompress.RISCVFiniteResult

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)

abbrev parserBytes (base : Addr) (s : CPU) : FieldElement :=
  let entered := finiteParserEntered base s
  (Crypto.BlsFpMul.RISCV64.readLimbs entered.mem
    (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion entered).base).bytes

attribute [local irreducible] finiteParserEntered Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion

theorem finite_parser_linked_success {base : Addr} {s t : CPU} {prefixEvents : List (List Access)}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (parserMember : (Crypto.BlsFpFromBytes.Standard.riscvInstructions, parserTarget base) ∈ polyChildren)
    (nestedMember : (Crypto.BlsFpMul.Standard.riscvInstructions,
      Crypto.BlsFpFromBytes.StandardRISCV64.multiplyBase (parserTarget base)) ∈ polyChildren)
    (squareMember : (Crypto.BlsFpMul.Standard.riscvInstructions, squareStandardTarget base) ∈ polyChildren)
    (cubeMember : (Crypto.BlsFpMul.Standard.riscvInstructions, cubeStandardTarget base) ∈ polyChildren)
    (addMember : (Crypto.BlsFpAdd.StandardImage.riscvInstructions, addStandardTarget base) ∈ scalarChildren)
    (accessS : FiniteCopyAccess s) (accessT : FiniteCopyAccess t)
    (ps : FiniteParserPlacement base s) (pt : FiniteParserPlacement base t)
    (rs : Replay base s prefixEvents (finiteParserEntered base s))
    (rt : Replay base t prefixEvents (finiteParserEntered base t))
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
    (refS : Crypto.BlsFpFromBytes.reference (parserBytes base s) = some decodedS)
    (refT : Crypto.BlsFpFromBytes.reference (parserBytes base t) = some decodedT)
    (signS : SignStandardResources base s) (signT : SignStandardResources base t)
    (signMember : (Crypto.BlsFpSignBit.Standard.riscvInstructions, signStandardTarget base) ∈ polyChildren)
    (canonicalMember : (Crypto.BlsFpCanonical.Standard.riscvInstructions,
      Crypto.BlsFpSignBit.RISCV64.StandardCall.canonicalBase (signStandardTarget base)) ∈ polyChildren)
    (mulMember : (Crypto.BlsFpMul.Standard.riscvInstructions,
      Crypto.BlsFpCanonical.RISCV64.StandardCall.multiplyBase
        (Crypto.BlsFpSignBit.RISCV64.StandardCall.canonicalBase (signStandardTarget base))) ∈ polyChildren)
    (yS yT : Nat)
    (rootS : Crypto.BlsFpSqrt.reference (EthLib.Base.ByteOrder.ofLE (Crypto.BlsG1Uncompress.rhs decodedS)) = some yS)
    (rootT : Crypto.BlsFpSqrt.reference (EthLib.Base.ByteOrder.ofLE (Crypto.BlsG1Uncompress.rhs decodedT)) = some yT)
    (sameSign : Crypto.BlsFpSignBit.reference (EthLib.Base.ByteOrder.toLE 48 yS) =
      Crypto.BlsFpSignBit.reference (EthLib.Base.ByteOrder.toLE 48 yT))
    (sameOutput : s.reg 18#5 = t.reg 18#5) (sameHeader : s.reg 19#5 = t.reg 19#5)
    (readsS : (Access.read (s.reg 2#5 + 192#64) .double).permitted s.mem = true)
    (readsT : (Access.read (t.reg 2#5 + 192#64) .double).permitted t.mem = true)
    (negS : NegStandardResources base s) (negT : NegStandardResources base t)
    (tailS : FiniteZAccess base s) (tailT : FiniteZAccess base t)
    (oneS : ∀ i < 48, let p := s.mem.perm (base + BitVec.ofNat 64 riscvOneDelta + BitVec.ofNat 64 i); (p.w && !p.x) = false)
    (oneT : ∀ i < 48, let p := t.mem.perm (base + BitVec.ofNat 64 riscvOneDelta + BitVec.ofNat 64 i); (p.w && !p.x) = false)
    (literalS : readWords s.mem (base + BitVec.ofNat 64 riscvOneDelta) =
      Crypto.BlsG1Uncompress.ARM64.imageLiteralWords .one)
    (literalT : readWords t.mem (base + BitVec.ofNat 64 riscvOneDelta) =
      Crypto.BlsG1Uncompress.ARM64.imageLiteralWords .one)
    (inputS inputT : FieldElement)
    (flagsS : inputS[0]'(by decide) &&& 0x80 ≠ 0 ∧ inputS[0]'(by decide) &&& 0x40 = 0)
    (flagsT : inputT[0]'(by decide) &&& 0x80 ≠ 0 ∧ inputT[0]'(by decide) &&& 0x40 = 0)
    (maskedS : parserBytes base s = inputS.set 0 (inputS[0]'(by decide) &&& 0x1f) (by decide))
    (maskedT : parserBytes base t = inputT.set 0 (inputT[0]'(by decide) &&& 0x1f) (by decide))
    (wireS : ((s.reg 19#5 >>> (5 : Nat)) &&& 1#64) =
      BitVec.ofNat 64 (decide (inputS[0]'(by decide) &&& 0x20 ≠ 0)).toNat)
    (wireT : ((t.reg 19#5 >>> (5 : Nat)) &&& 1#64) =
      BitVec.ofNat 64 (decide (inputT[0]'(by decide) &&& 0x20 ≠ 0)).toNat)
    (negMember : (Crypto.BlsFpNeg.StandardImage.riscvInstructions, negStandardTarget base) ∈ scalarChildren) :
    ∃ events outS outT,
      events.length ≤ prefixEvents.length + Crypto.BlsFpSqrt.RISCV64.Standard.instructionBound + 32000 ∧ ExtendedReplay base polyChildren scalarChildren s events outS ∧
      ExtendedReplay base polyChildren scalarChildren t events outT ∧
      outS.reg 10#5 = 0#64 ∧ outT.reg 10#5 = 0#64 ∧
      outS.reg 2#5 = s.reg 2#5 + 320#64 ∧ outT.reg 2#5 = t.reg 2#5 + 320#64 ∧
      Crypto.BlsG1Uncompress.reference inputS = some (readPoint outS.mem (s.reg 18#5)) ∧
      Crypto.BlsG1Uncompress.reference inputT = some (readPoint outT.mem (t.reg 18#5)) ∧
      RestoredSlots (s.reg 2#5) outS ∧ RestoredSlots (t.reg 2#5) outT := by
  obtain ⟨events, outS, outT, eventsLen, pathS, pathT, yOutS, yOutT, codeS, codeT, spS, spT, xOutS, xOutT, zOutS, zOutT, slotsS, slotsT⟩ :=
    finite_parser_sign_return parserMember nestedMember squareMember cubeMember addMember accessS accessT ps pt rs rt
      sameStack goodS goodT imageS imageT entryS entryT squareS squareT cubeS cubeT addS addT sqrtS sqrtT
      decodedS decodedT refS refT signS signT signMember canonicalMember mulMember yS yT rootS rootT sameSign
      sameOutput sameHeader readsS readsT negS negT tailS tailT oneS oneT
      (one_value_of_image_words _ _ literalS) (one_value_of_image_words _ _ literalT) negMember
  have pointS := finite_point_read outS.mem (s.reg 18#5) inputS decodedS yS
    (sqrt_reference_canonical rootS) xOutS (by rw [← wireS]; exact yOutS) zOutS
  have pointT := finite_point_read outT.mem (t.reg 18#5) inputT decodedT yT
    (sqrt_reference_canonical rootT) xOutT (by rw [← wireT, ← sameHeader]; exact yOutT) zOutT
  have inputRefS := finite_input_success inputS decodedS yS flagsS.1 flagsS.2
    ((congrArg Crypto.BlsFpFromBytes.reference maskedS).symm.trans refS) rootS
  have inputRefT := finite_input_success inputT decodedT yT flagsT.1 flagsT.2
    ((congrArg Crypto.BlsFpFromBytes.reference maskedT).symm.trans refT) rootT
  exact ⟨events, outS, outT, eventsLen, pathS, pathT, codeS, codeT, spS, spT,
    inputRefS.trans (congrArg some pointS.symm), inputRefT.trans (congrArg some pointT.symm), slotsS, slotsT⟩

end Crypto.BlsG1Uncompress.RISCV64
