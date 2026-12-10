import Proofs.BlsG1Uncompress.RISCVSqrtStandardCall
import Proofs.BlsG1Uncompress.RISCVSqrtStandardResources

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFpSqrt.RISCV64.Standard
open Crypto.BlsFpMul.RISCV64 (readLimbs)

attribute [local irreducible] sqrtStandardEntered Crypto.BlsFp2Sgn0.RISCV64.execute

theorem sqrt_after_mixed {base : Addr} {s t readyS readyT : CPU}
    {seen : List (List Access)} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (runS : StandardMixedReplay base polyChildren scalarChildren s seen readyS)
    (runT : StandardMixedReplay base polyChildren scalarChildren t seen readyT)
    (pcS : readyS.pc = base + 0x12a#64) (pcT : readyT.pc = base + 0x12a#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (stackS : readyS.reg 2#5 = s.reg 2#5) (stackT : readyT.reg 2#5 = t.reg 2#5)
    (sameStack : s.reg 2#5 = t.reg 2#5)
    (resS : SqrtStandardResources base s) (resT : SqrtStandardResources base t)
    (boundS : (readLimbs readyS.mem (readyS.reg 2#5 + 144#64)).value < Crypto.BlsFpNeg.modulus)
    (boundT : (readLimbs readyT.mem (readyT.reg 2#5 + 144#64)).value < Crypto.BlsFpNeg.modulus)
    (acceptSame : accepted (sqrtStandardEntered base readyS) = accepted (sqrtStandardEntered base readyT)) :
    ∃ events outS outT,
      events.length ≤ seen.length + Crypto.BlsFpSqrt.RISCV64.Standard.instructionBound + 200 ∧ ExtendedReplay base polyChildren scalarChildren s events outS ∧
      ExtendedReplay base polyChildren scalarChildren t events outT ∧
      (∀ n, Crypto.BlsFpSqrt.reference (inputValue (sqrtStandardEntered base readyS)) = some n →
        (readLimbs outS.mem (outputArea (sqrtStandardEntered base readyS)).base).value = n) ∧
      (∀ n, Crypto.BlsFpSqrt.reference (inputValue (sqrtStandardEntered base readyT)) = some n →
        (readLimbs outT.mem (outputArea (sqrtStandardEntered base readyT)).base).value = n) ∧
      (Crypto.BlsFpSqrt.reference (inputValue (sqrtStandardEntered base readyS)) = none → ∀ p,
        (outputArea (sqrtStandardEntered base readyS)).Contains p → outS.mem.cells p = readyS.mem.cells p) ∧
      (Crypto.BlsFpSqrt.reference (inputValue (sqrtStandardEntered base readyT)) = none → ∀ p,
        (outputArea (sqrtStandardEntered base readyT)).Contains p → outT.mem.cells p = readyT.mem.cells p) ∧
      outS.reg 10#5 = BitVec.ofNat 64 (Crypto.BlsFpSqrt.status (Crypto.BlsFpSqrt.reference (inputValue (sqrtStandardEntered base readyS)))) ∧
      outT.reg 10#5 = BitVec.ofNat 64 (Crypto.BlsFpSqrt.status (Crypto.BlsFpSqrt.reference (inputValue (sqrtStandardEntered base readyT)))) ∧
      outS.pc = sqrtStandardResume base ∧ outT.pc = sqrtStandardResume base ∧
      outS.reg 2#5 = s.reg 2#5 ∧ outT.reg 2#5 = t.reg 2#5 ∧
      outS.reg 18#5 = readyS.reg 18#5 ∧ outT.reg 18#5 = readyT.reg 18#5 ∧
      outS.reg 19#5 = readyS.reg 19#5 ∧ outT.reg 19#5 = readyT.reg 19#5 ∧
      readLimbs outS.mem (s.reg 2#5) = readLimbs readyS.mem (s.reg 2#5) ∧
      readLimbs outT.mem (t.reg 2#5) = readLimbs readyT.mem (t.reg 2#5) := by
  have callerS := sqrt_standard_caller (sqrt_standard_resources_after resS runS stackS boundS)
  have callerT := sqrt_standard_caller (sqrt_standard_resources_after resT runT stackT boundT)
  obtain ⟨is, es⟩ := runS.keeps_wrapper imageS entryS
  obtain ⟨it, et⟩ := runT.keeps_wrapper imageT entryT
  have stack : readyS.reg 2#5 = readyT.reg 2#5 := stackS.trans (sameStack.trans stackT.symm)
  obtain ⟨suffix, outS, outT, suffixLen, pathS, pathT, valueS, valueT, failureS, failureT, codeS, codeT, retS, retT, spS, spT, ptrS, ptrT, headS, headT, xS, xT⟩ :=
    sqrt_standard_call_trace pcS pcT is it es et stack (by rw [stackS]; exact resS.upper) (by rw [stackT]; exact resT.upper) callerS callerT acceptSame
  rw [stackS] at xS
  rw [stackT] at xT
  have prefixS : ExtendedReplay base polyChildren scalarChildren s seen readyS := by
    simpa only [List.append_nil] using ExtendedReplay.mixed runS (ExtendedReplay.nil _)
  have prefixT : ExtendedReplay base polyChildren scalarChildren t seen readyT := by
    simpa only [List.append_nil] using ExtendedReplay.mixed runT (ExtendedReplay.nil _)
  exact ⟨seen ++ suffix, outS, outT, (by simp only [List.length_append]; omega), prefixS.append pathS, prefixT.append pathT, valueS, valueT,
    failureS, failureT, codeS, codeT, retS, retT, spS.trans stackS, spT.trans stackT, ptrS, ptrT, headS, headT, xS, xT⟩

end Crypto.BlsG1Uncompress.RISCV64
