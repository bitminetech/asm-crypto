import Proofs.BlsG1Uncompress.RISCVSignNegateReturn

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)

theorem finite_parser_sign_return {base : Addr} {s t : CPU} {prefixEvents : List (List Access)}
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
    (literalS : (Crypto.BlsFpNeg.ARM64.readWords s.mem (base + BitVec.ofNat 64 riscvOneDelta)).bytes = EthLib.Base.ByteOrder.toLE 48 (2 ^ 384 % Crypto.BlsFpNeg.modulus))
    (literalT : (Crypto.BlsFpNeg.ARM64.readWords t.mem (base + BitVec.ofNat 64 riscvOneDelta)).bytes = EthLib.Base.ByteOrder.toLE 48 (2 ^ 384 % Crypto.BlsFpNeg.modulus))
    (negMember : (Crypto.BlsFpNeg.StandardImage.riscvInstructions, negStandardTarget base) ∈ scalarChildren) :
    ∃ events outS outT,
      events.length ≤ prefixEvents.length + Crypto.BlsFpSqrt.RISCV64.Standard.instructionBound + 32000 ∧ ExtendedReplay base polyChildren scalarChildren s events outS ∧
      ExtendedReplay base polyChildren scalarChildren t events outT ∧
      (Crypto.BlsFpNeg.ARM64.readWords outS.mem (s.reg 18#5 + 48#64)).bytes =
        EthLib.Base.ByteOrder.toLE 48 (if Crypto.BlsFpSignBit.reference (EthLib.Base.ByteOrder.toLE 48 yS) = ((s.reg 19#5 >>> (5 : Nat)) &&& 1#64)
          then yS else Crypto.BlsFpNeg.ethlibReference (EthLib.Base.ByteOrder.toLE 48 yS)) ∧
      (Crypto.BlsFpNeg.ARM64.readWords outT.mem (t.reg 18#5 + 48#64)).bytes =
        EthLib.Base.ByteOrder.toLE 48 (if Crypto.BlsFpSignBit.reference (EthLib.Base.ByteOrder.toLE 48 yT) = ((s.reg 19#5 >>> (5 : Nat)) &&& 1#64)
          then yT else Crypto.BlsFpNeg.ethlibReference (EthLib.Base.ByteOrder.toLE 48 yT)) ∧
      outS.reg 10#5 = 0#64 ∧ outT.reg 10#5 = 0#64 ∧
      outS.reg 2#5 = s.reg 2#5 + 320#64 ∧ outT.reg 2#5 = t.reg 2#5 + 320#64 ∧
      (Crypto.BlsFpNeg.ARM64.readWords outS.mem (s.reg 18#5)).bytes = decodedS ∧
      (Crypto.BlsFpNeg.ARM64.readWords outT.mem (t.reg 18#5)).bytes = decodedT ∧
      (Crypto.BlsFpNeg.ARM64.readWords outS.mem (s.reg 18#5 + 96#64)).bytes = EthLib.Base.ByteOrder.toLE 48 (2 ^ 384 % Crypto.BlsFpNeg.modulus) ∧
      (Crypto.BlsFpNeg.ARM64.readWords outT.mem (t.reg 18#5 + 96#64)).bytes = EthLib.Base.ByteOrder.toLE 48 (2 ^ 384 % Crypto.BlsFpNeg.modulus) ∧
      RestoredSlots (s.reg 2#5) outS ∧ RestoredSlots (t.reg 2#5) outT := by
  obtain ⟨seen, readyS, readyT, seenLen, runS, runT, signOutS, signOutT, valS, valT, pcS, pcT,
      spS, spT, ptrS, ptrT, headS, headT, xS, xT⟩ :=
    finite_parser_sqrt_sign_paired parserMember nestedMember squareMember cubeMember addMember accessS accessT ps pt rs rt
      sameStack goodS goodT imageS imageT entryS entryT squareS squareT cubeS cubeT addS addT sqrtS sqrtT decodedS decodedT refS refT
      signS signT signMember canonicalMember mulMember yS yT rootS rootT
  have signSame : readyS.mem.read64 (readyS.reg 2#5 + 192#64) = readyT.mem.read64 (readyT.reg 2#5 + 192#64) := by
    rw [spS, spT, signOutS, signOutT, sameSign]
  have headSame : readyS.reg 19#5 = readyT.reg 19#5 := headS.trans (sameHeader.trans headT.symm)
  by_cases matchingCase : Crypto.BlsFpSignBit.reference (EthLib.Base.ByteOrder.toLE 48 yS) = ((s.reg 19#5 >>> (5 : Nat)) &&& 1#64)
  · have accept : readyS.mem.read64 (readyS.reg 2#5 + 192#64) = ((readyS.reg 19#5 >>> (5 : Nat)) &&& 1#64) := by
      rw [spS, signOutS, headS]; exact matchingCase
    obtain ⟨events, outS, outT, eventsLen, pathS, pathT, bytesS, bytesT, statusS, statusT, endS, endT, xOutS, xOutT, zOutS, zOutT, slotsS, slotsT⟩ :=
      sign_match_return runS runT pcS pcT spS spT sameStack sameOutput ptrS ptrT headSame signSame accept
        imageS imageT entryS entryT readsS readsT (by have h := negS.upper; omega) (by have h := negT.upper; omega)
        tailS tailT oneS oneT yS yT valS valT
    exact ⟨events, outS, outT, (by omega), pathS, pathT, by simpa [matchingCase] using bytesS,
      by simpa [← sameSign, matchingCase] using bytesT, statusS, statusT, endS, endT, xOutS.trans xS, xOutT.trans xT, zOutS.trans literalS, zOutT.trans literalT, slotsS, slotsT⟩
  · have reject : readyS.mem.read64 (readyS.reg 2#5 + 192#64) ≠ ((readyS.reg 19#5 >>> (5 : Nat)) &&& 1#64) := by
      rw [spS, signOutS, headS]; exact matchingCase
    obtain ⟨events, outS, outT, eventsLen, pathS, pathT, bytesS, bytesT, statusS, statusT, endS, endT, xOutS, xOutT, zOutS, zOutT, slotsS, slotsT⟩ :=
      sign_negate_return negMember runS runT pcS pcT spS spT sameStack sameOutput ptrS ptrT headSame signSame reject
        imageS imageT entryS entryT readsS readsT negS negT tailS tailT oneS oneT _ _ yS yT rootS rootT valS valT
    exact ⟨events, outS, outT, by omega, pathS, pathT, by simpa [matchingCase] using bytesS,
      by simpa [← sameSign, matchingCase] using bytesT, statusS, statusT, endS, endT, xOutS.trans xS, xOutT.trans xT, zOutS.trans literalS, zOutT.trans literalT, slotsS, slotsT⟩

end Crypto.BlsG1Uncompress.RISCV64
