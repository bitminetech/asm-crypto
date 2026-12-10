import Proofs.BlsG1Uncompress.RISCVExtendedReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFpSqrt.RISCV64.Standard
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpSqrt (reference status)


theorem sqrt_entered_saved (base : Addr) (s : CPU) (r : Crypto.RISCV64.Reg)
    (kept : ∀ op ∈ sqrtStandardSetup, op.registerTarget ≠ some r) (notLink : r ≠ 1#5) :
    (sqrtStandardEntered base s).reg r = s.reg r := by
  have setup : (Crypto.BlsFp2Sgn0.RISCV64.execute sqrtStandardSetup s).reg r = s.reg r := by
    exact Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ kept
  have ne : 1 ≠ r.toNat := by
    intro h; apply notLink; apply BitVec.eq_of_toNat_eq; simpa using h.symm
  unfold sqrtStandardEntered
  simp only [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Vector.getElem_set]
  have ne' : (1#5).toNat ≠ r.toNat := ne
  simp only [ne', ↓reduceIte]
  simpa only [Crypto.RISCV64.CPU.reg] using setup

attribute [local irreducible] Crypto.BlsFp2Sgn0.RISCV64.execute sqrtStandardEntered

theorem sqrt_standard_call_trace {base : Addr} {s t : CPU}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (pcS : s.pc = base + 0x12a#64) (pcT : t.pc = base + 0x12a#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (stack : s.reg 2#5 = t.reg 2#5)
    (hs : StandardSqrtCaller (sqrtStandardTarget base) (sqrtStandardEntered base s))
    (ht : StandardSqrtCaller (sqrtStandardTarget base) (sqrtStandardEntered base t))
    (acceptSame : accepted (sqrtStandardEntered base s) = accepted (sqrtStandardEntered base t)) :
    ∃ events outS outT,
      ExtendedReplay base polyChildren scalarChildren s events outS ∧
      ExtendedReplay base polyChildren scalarChildren t events outT ∧
      (∀ n, Crypto.BlsFpSqrt.reference (inputValue (sqrtStandardEntered base s)) = some n →
        (readLimbs outS.mem (outputArea (sqrtStandardEntered base s)).base).value = n) ∧
      (∀ n, Crypto.BlsFpSqrt.reference (inputValue (sqrtStandardEntered base t)) = some n →
        (readLimbs outT.mem (outputArea (sqrtStandardEntered base t)).base).value = n) ∧
      (Crypto.BlsFpSqrt.reference (inputValue (sqrtStandardEntered base s)) = none → ∀ p,
        (outputArea (sqrtStandardEntered base s)).Contains p → outS.mem.cells p = s.mem.cells p) ∧
      (Crypto.BlsFpSqrt.reference (inputValue (sqrtStandardEntered base t)) = none → ∀ p,
        (outputArea (sqrtStandardEntered base t)).Contains p → outT.mem.cells p = t.mem.cells p) ∧
      outS.reg 10#5 = BitVec.ofNat 64 (Crypto.BlsFpSqrt.status (Crypto.BlsFpSqrt.reference (inputValue (sqrtStandardEntered base s)))) ∧
      outT.reg 10#5 = BitVec.ofNat 64 (Crypto.BlsFpSqrt.status (Crypto.BlsFpSqrt.reference (inputValue (sqrtStandardEntered base t)))) ∧
      outS.pc = sqrtStandardResume base ∧ outT.pc = sqrtStandardResume base ∧
      outS.reg 2#5 = s.reg 2#5 ∧ outT.reg 2#5 = t.reg 2#5 ∧
      outS.reg 18#5 = s.reg 18#5 ∧ outT.reg 18#5 = t.reg 18#5 ∧
      outS.reg 19#5 = s.reg 19#5 ∧ outT.reg 19#5 = t.reg 19#5 := by
  have regsS := sqrt_standard_entered base s
  have regsT := sqrt_standard_entered base t
  have stackChild : (sqrtStandardEntered base s).reg 2#5 = (sqrtStandardEntered base t).reg 2#5 :=
    regsS.2.2.1.trans (stack.trans regsT.2.2.1.symm)
  have input : (inputArea (sqrtStandardEntered base s)).base = (inputArea (sqrtStandardEntered base t)).base := by
    simp only [inputArea, regsS.2.2.2.1, regsT.2.2.2.1, stack]
  have output : (outputArea (sqrtStandardEntered base s)).base = (outputArea (sqrtStandardEntered base t)).base := by
    simp only [outputArea, regsS.2.2.2.2.1, regsT.2.2.2.2.1, stack]
  have link : (sqrtStandardEntered base s).reg 1#5 = (sqrtStandardEntered base t).reg 1#5 :=
    regsS.2.1.trans regsT.2.1.symm
  obtain ⟨a, preS, preT⟩ := sqrt_standard_entry_trace s t pcS pcT imageS imageT entryS entryT
  obtain ⟨b, outS, outT, runS, runT, valueS, valueT, failureS, failureT, codeS, codeT,
    returnS, returnT, stackS, stackT, _, _, savedS, savedT⟩ := sqrt_standard_paired hs ht stackChild input output link acceptSame
  have pathS : ExtendedReplay base polyChildren scalarChildren s (a ++ b) outS := by
    simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly preS.linked (StandardMixedReplay.nil _))
      (ExtendedReplay.sqrt runS (ExtendedReplay.nil _))
  have pathT : ExtendedReplay base polyChildren scalarChildren t (a ++ b) outT := by
    simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly preT.linked (StandardMixedReplay.nil _))
      (ExtendedReplay.sqrt runT (ExtendedReplay.nil _))
  refine ⟨_, _, _, pathS, pathT, valueS, valueT, ?_, ?_, codeS, codeT,
    returnS.trans regsS.2.1, returnT.trans regsT.2.1,
    stackS.trans regsS.2.2.1, stackT.trans regsT.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro failed p inside
    rw [failureS failed p inside]
    rw [regsS.2.2.2.2.2]
  · intro failed p inside
    rw [failureT failed p inside]
    rw [regsT.2.2.2.2.2]
  · simpa [Crypto.HMACSHA256.RISCV64.frameSlot, Crypto.HMACSHA256.RISCV64.frameSlots, sqrt_entered_saved base s 18#5 (by decide +kernel) (by decide)] using savedS (3 : Fin 13)
  · simpa [Crypto.HMACSHA256.RISCV64.frameSlot, Crypto.HMACSHA256.RISCV64.frameSlots, sqrt_entered_saved base t 18#5 (by decide +kernel) (by decide)] using savedT (3 : Fin 13)
  · simpa [Crypto.HMACSHA256.RISCV64.frameSlot, Crypto.HMACSHA256.RISCV64.frameSlots, sqrt_entered_saved base s 19#5 (by decide +kernel) (by decide)] using savedS (4 : Fin 13)
  · simpa [Crypto.HMACSHA256.RISCV64.frameSlot, Crypto.HMACSHA256.RISCV64.frameSlots, sqrt_entered_saved base t 19#5 (by decide +kernel) (by decide)] using savedT (4 : Fin 13)

end Crypto.BlsG1Uncompress.RISCV64
