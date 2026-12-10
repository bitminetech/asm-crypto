import Proofs.BlsG1Uncompress.RISCVSignDispatch
import Proofs.BlsG1Uncompress.RISCVNegCopyResources
import Proofs.BlsG1Uncompress.RISCVParserSqrtSign

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg.RISCV64.Standard (memoryWords)

theorem sign_negate_after {base : Addr} {s t readyS readyT : CPU} {seen : List (List Access)}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (member : (Crypto.BlsFpNeg.StandardImage.riscvInstructions, negStandardTarget base) ∈ scalarChildren)
    (runS : ExtendedReplay base polyChildren scalarChildren s seen readyS)
    (runT : ExtendedReplay base polyChildren scalarChildren t seen readyT)
    (pcS : readyS.pc = signStandardResume base) (pcT : readyT.pc = signStandardResume base)
    (stackS : readyS.reg 2#5 = s.reg 2#5) (stackT : readyT.reg 2#5 = t.reg 2#5)
    (sameStack : s.reg 2#5 = t.reg 2#5) (header : readyS.reg 19#5 = readyT.reg 19#5)
    (sign : readyS.mem.read64 (readyS.reg 2#5 + 192#64) = readyT.mem.read64 (readyT.reg 2#5 + 192#64))
    (different : readyS.mem.read64 (readyS.reg 2#5 + 192#64) ≠ ((readyS.reg 19#5 >>> (5 : Nat)) &&& 1#64))
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (readsS : (Access.read (s.reg 2#5 + 192#64) .double).permitted s.mem = true)
    (readsT : (Access.read (t.reg 2#5 + 192#64) .double).permitted t.mem = true)
    (hs : NegStandardResources base s) (ht : NegStandardResources base t)
    (boundS : (memoryWords readyS (s.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus)
    (boundT : (memoryWords readyT (t.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus) :
    ∃ events outS outT,
      events.length ≤ seen.length + 5400 ∧ ExtendedReplay base polyChildren scalarChildren s events outS ∧
      ExtendedReplay base polyChildren scalarChildren t events outT ∧
      (memoryWords outS (s.reg 2#5 + 48#64)).value = Crypto.BlsFpNeg.ethlibReference (memoryWords readyS (s.reg 2#5 + 48#64)).bytes ∧
      (memoryWords outT (t.reg 2#5 + 48#64)).value = Crypto.BlsFpNeg.ethlibReference (memoryWords readyT (t.reg 2#5 + 48#64)).bytes ∧
      outS.reg 10#5 = 0#64 ∧ outT.reg 10#5 = 0#64 ∧
      outS.pc = negStandardResume base &&& ~~~(1#64) ∧ outT.pc = negStandardResume base &&& ~~~(1#64) ∧
      outS.reg 2#5 = s.reg 2#5 ∧ outT.reg 2#5 = t.reg 2#5 ∧
      outS.reg 18#5 = readyS.reg 18#5 ∧ outT.reg 18#5 = readyT.reg 18#5 ∧
      Crypto.BlsFpNeg.ARM64.readWords outS.mem (s.reg 2#5) = Crypto.BlsFpNeg.ARM64.readWords readyS.mem (s.reg 2#5) ∧
      Crypto.BlsFpNeg.ARM64.readWords outT.mem (t.reg 2#5) = Crypto.BlsFpNeg.ARM64.readWords readyT.mem (t.reg 2#5) := by
  obtain ⟨a, left, right, aLen, frontS, frontT, _, dest, spS, spT, memS, memT, outS0, outT0⟩ :=
    sign_dispatch_after runS runT pcS pcT stackS stackT sameStack header sign imageS imageT entryS entryT readsS readsT
  obtain ⟨pcL, pcR⟩ := dest different
  obtain ⟨is, es⟩ := frontS.keeps_wrapper imageS entryS
  obtain ⟨it, et⟩ := frontT.keeps_wrapper imageT entryT
  have resS := neg_resources_preserved hs frontS spS
  have resT := neg_resources_preserved ht frontT spT
  have flow : PublicFlow [0#5, 2#5] left right := by
    refine ⟨pcL.trans pcR.symm, ?_⟩
    intro r hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact spS.trans (sameStack.trans spT.symm)
  have leftBound : (memoryWords left (left.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus := by
    rw [spS]; change (Crypto.BlsFpNeg.ARM64.readWords left.mem (s.reg 2#5 + 48#64)).value < _
    rw [memS]; exact boundS
  have rightBound : (memoryWords right (right.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus := by
    rw [spT]; change (Crypto.BlsFpNeg.ARM64.readWords right.mem (t.reg 2#5 + 48#64)).value < _
    rw [memT]; exact boundT
  obtain ⟨b, outS, outT, bLen, backS, backT, valueS, valueT, statusS, statusT, retS, retT, endS, endT, savedS, savedT, frameS, frameT⟩ :=
    neg_copy_call_with_resources member pcL pcR is it es et flow (spS.trans (sameStack.trans spT.symm)) resS resT leftBound rightBound
  rw [spS] at valueS
  rw [spT] at valueT
  change (memoryWords outS (s.reg 2#5 + 48#64)).value = Crypto.BlsFpNeg.ethlibReference
    (Crypto.BlsFpNeg.ARM64.readWords left.mem (s.reg 2#5 + 48#64)).bytes at valueS
  change (memoryWords outT (t.reg 2#5 + 48#64)).value = Crypto.BlsFpNeg.ethlibReference
    (Crypto.BlsFpNeg.ARM64.readWords right.mem (t.reg 2#5 + 48#64)).bytes at valueT
  rw [memS] at valueS
  rw [memT] at valueT
  rw [spS, memS] at frameS
  rw [spT, memT] at frameT
  exact ⟨_, outS, outT, (by simp only [List.length_append]; omega), frontS.append backS, frontT.append backT, valueS, valueT, statusS, statusT, retS, retT,
    endS.trans spS, endT.trans spT, savedS.trans outS0, savedT.trans outT0, frameS, frameT⟩

theorem sign_negate_reference {base : Addr} {s t readyS readyT : CPU} {seen : List (List Access)}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (member : (Crypto.BlsFpNeg.StandardImage.riscvInstructions, negStandardTarget base) ∈ scalarChildren)
    (runS : ExtendedReplay base polyChildren scalarChildren s seen readyS)
    (runT : ExtendedReplay base polyChildren scalarChildren t seen readyT)
    (pcS : readyS.pc = signStandardResume base) (pcT : readyT.pc = signStandardResume base)
    (stackS : readyS.reg 2#5 = s.reg 2#5) (stackT : readyT.reg 2#5 = t.reg 2#5)
    (sameStack : s.reg 2#5 = t.reg 2#5) (header : readyS.reg 19#5 = readyT.reg 19#5)
    (sign : readyS.mem.read64 (readyS.reg 2#5 + 192#64) = readyT.mem.read64 (readyT.reg 2#5 + 192#64))
    (different : readyS.mem.read64 (readyS.reg 2#5 + 192#64) ≠ ((readyS.reg 19#5 >>> (5 : Nat)) &&& 1#64))
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (readsS : (Access.read (s.reg 2#5 + 192#64) .double).permitted s.mem = true)
    (readsT : (Access.read (t.reg 2#5 + 192#64) .double).permitted t.mem = true)
    (hs : NegStandardResources base s) (ht : NegStandardResources base t)
    (xS xT yS yT : Nat)
    (rootS : Crypto.BlsFpSqrt.reference xS = some yS)
    (rootT : Crypto.BlsFpSqrt.reference xT = some yT)
    (valS : (memoryWords readyS (s.reg 2#5 + 48#64)).value = yS)
    (valT : (memoryWords readyT (t.reg 2#5 + 48#64)).value = yT) :
    ∃ events outS outT,
      events.length ≤ seen.length + 5400 ∧ ExtendedReplay base polyChildren scalarChildren s events outS ∧
      ExtendedReplay base polyChildren scalarChildren t events outT ∧
      (memoryWords outS (s.reg 2#5 + 48#64)).value = Crypto.BlsFpNeg.ethlibReference (EthLib.Base.ByteOrder.toLE 48 yS) ∧
      (memoryWords outT (t.reg 2#5 + 48#64)).value = Crypto.BlsFpNeg.ethlibReference (EthLib.Base.ByteOrder.toLE 48 yT) ∧
      outS.reg 10#5 = 0#64 ∧ outT.reg 10#5 = 0#64 ∧
      outS.pc = negStandardResume base &&& ~~~(1#64) ∧ outT.pc = negStandardResume base &&& ~~~(1#64) ∧
      outS.reg 2#5 = s.reg 2#5 ∧ outT.reg 2#5 = t.reg 2#5 ∧
      outS.reg 18#5 = readyS.reg 18#5 ∧ outT.reg 18#5 = readyT.reg 18#5 ∧
      Crypto.BlsFpNeg.ARM64.readWords outS.mem (s.reg 2#5) = Crypto.BlsFpNeg.ARM64.readWords readyS.mem (s.reg 2#5) ∧
      Crypto.BlsFpNeg.ARM64.readWords outT.mem (t.reg 2#5) = Crypto.BlsFpNeg.ARM64.readWords readyT.mem (t.reg 2#5) := by
  have boundS : (memoryWords readyS (s.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus := by
    rw [valS]; exact sqrt_reference_canonical rootS
  have boundT : (memoryWords readyT (t.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus := by
    rw [valT]; exact sqrt_reference_canonical rootT
  obtain ⟨events, outS, outT, eventsLen, runS, runT, resultS, resultT, statusS, statusT, retS, retT, spS, spT, savedS, savedT, frameS, frameT⟩ :=
    sign_negate_after member runS runT pcS pcT stackS stackT sameStack header sign different imageS imageT entryS entryT
      readsS readsT hs ht boundS boundT
  rw [sign_input_bytes _ yS valS] at resultS
  rw [sign_input_bytes _ yT valT] at resultT
  exact ⟨events, outS, outT, eventsLen, runS, runT, resultS, resultT, statusS, statusT, retS, retT, spS, spT, savedS, savedT, frameS, frameT⟩

end Crypto.BlsG1Uncompress.RISCV64
