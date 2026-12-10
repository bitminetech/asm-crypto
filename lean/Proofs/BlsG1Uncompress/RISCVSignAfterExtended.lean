import Proofs.BlsG1Uncompress.RISCVSignStandardCall
import Proofs.BlsG1Uncompress.RISCVSignStandardResources

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpSignBit.RISCV64.StandardCall (canonicalBase)

theorem sign_after_extended {base : Addr} {s t readyS readyT : CPU}
    {seen : List (List Access)} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (signMember : (Crypto.BlsFpSignBit.Standard.riscvInstructions, signStandardTarget base) ∈ polyChildren)
    (canonicalMember : (Crypto.BlsFpCanonical.Standard.riscvInstructions, canonicalBase (signStandardTarget base)) ∈ polyChildren)
    (mulMember : (Crypto.BlsFpMul.Standard.riscvInstructions,
      Crypto.BlsFpCanonical.RISCV64.StandardCall.multiplyBase (canonicalBase (signStandardTarget base))) ∈ polyChildren)
    (runS : ExtendedReplay base polyChildren scalarChildren s seen readyS)
    (runT : ExtendedReplay base polyChildren scalarChildren t seen readyT)
    (pcS : readyS.pc = base + 0x134#64) (pcT : readyT.pc = base + 0x134#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (stackS : readyS.reg 2#5 = s.reg 2#5) (stackT : readyT.reg 2#5 = t.reg 2#5)
    (sameStack : s.reg 2#5 = t.reg 2#5)
    (resS : SignStandardResources base s) (resT : SignStandardResources base t)
    (boundS : (readLimbs readyS.mem (readyS.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus)
    (boundT : (readLimbs readyT.mem (readyT.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus) :
    ∃ events outS outT,
      events.length ≤ seen.length + 5200 ∧ ExtendedReplay base polyChildren scalarChildren s events outS ∧
      ExtendedReplay base polyChildren scalarChildren t events outT ∧
      outS.mem.read64 (s.reg 2#5 + 192#64) = Crypto.BlsFpSignBit.reference (readLimbs readyS.mem (s.reg 2#5 + 48#64)).bytes ∧
      outT.mem.read64 (t.reg 2#5 + 192#64) = Crypto.BlsFpSignBit.reference (readLimbs readyT.mem (t.reg 2#5 + 48#64)).bytes ∧
      readLimbs outS.mem (s.reg 2#5 + 48#64) = readLimbs readyS.mem (s.reg 2#5 + 48#64) ∧
      readLimbs outT.mem (t.reg 2#5 + 48#64) = readLimbs readyT.mem (t.reg 2#5 + 48#64) ∧
      outS.reg 10#5 = 0#64 ∧ outT.reg 10#5 = 0#64 ∧
      outS.pc = signStandardResume base ∧ outT.pc = signStandardResume base ∧
      outS.reg 2#5 = s.reg 2#5 ∧ outT.reg 2#5 = t.reg 2#5 ∧
      outS.reg 18#5 = readyS.reg 18#5 ∧ outT.reg 18#5 = readyT.reg 18#5 ∧
      outS.reg 19#5 = readyS.reg 19#5 ∧ outT.reg 19#5 = readyT.reg 19#5 ∧
      readLimbs outS.mem (s.reg 2#5) = readLimbs readyS.mem (s.reg 2#5) ∧
      readLimbs outT.mem (t.reg 2#5) = readLimbs readyT.mem (t.reg 2#5) := by
  have callerS := sign_standard_caller (sign_standard_resources_after resS runS stackS boundS)
  have callerT := sign_standard_caller (sign_standard_resources_after resT runT stackT boundT)
  obtain ⟨is, es⟩ := runS.keeps_wrapper imageS entryS
  obtain ⟨it, et⟩ := runT.keeps_wrapper imageT entryT
  have stack : readyS.reg 2#5 = readyT.reg 2#5 := stackS.trans (sameStack.trans stackT.symm)
  obtain ⟨suffix, outS, outT, suffixLen, pathS, pathT, valueS, valueT, preservedS, preservedT, codeS, codeT, retS, retT, spS, spT, ptrS, ptrT, headS, headT, xS, xT⟩ :=
    sign_standard_call_trace signMember canonicalMember mulMember pcS pcT is it es et stack (by rw [stackS]; exact resS.upper) (by rw [stackT]; exact resT.upper) callerS callerT
  rw [stackS] at valueS preservedS xS
  rw [stackT] at valueT preservedT xT
  exact ⟨seen ++ suffix, outS, outT, (by simp only [List.length_append]; omega), runS.append pathS, runT.append pathT, valueS, valueT, preservedS, preservedT,
    codeS, codeT, retS, retT, spS.trans stackS, spT.trans stackT, ptrS, ptrT, headS, headT, xS, xT⟩

end Crypto.BlsG1Uncompress.RISCV64
