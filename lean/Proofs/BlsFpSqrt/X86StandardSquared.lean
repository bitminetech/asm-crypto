import Proofs.BlsFpSqrt.X86StandardSquareMemory
namespace Crypto.BlsFpSqrt.X86_64.Standard
set_option maxRecDepth 16000
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.BlsFpMul.X86_64 (readLimbs)

structure Squared {fast : Bool} {base : Val} (c : Invocation fast base) (out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = base + 57#64
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp - 152#64
  savedInput : out.regs.get .rbp = (inputArea c.cpu).base
  savedOutput : out.regs.get .rbx = (outputArea c.cpu).base
  value : (readLimbs out.mem (squareArea c.cpu).base).value = squareValue c.cpu
  candidate : (readLimbs out.mem (candidateArea c.cpu).base).value = candidateValue c.cpu
  saved : ∀ p, (savedArea c.cpu).Contains p → out.mem.read p = (pushedMemory c.cpu 6).read p
  unchanged : ∀ p, ¬(frame c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p

theorem square_done {base : Val} {c : Invocation false base} {s out : Cpu} {answer : Crypto.BlsFpNeg.Words}
    (p : Powered c s) (code : Crypto.BlsFpMul.X86_64.StandardCall.loaded (multiplyAt false base) (squareEntry false base s))
    (result : Crypto.BlsFpMul.X86_64.StandardCall.NativeResult (squareEntry false base s) out answer) : Squared c out := by
  let inv := squareInvocation p code
  have noop (x : Val) : ¬(Crypto.BlsFpMul.X86_64.StandardCall.scratchRegion (squareEntry false base s)).Contains x →
      ¬(Crypto.BlsFpMul.X86_64.StandardCall.resultRegion (squareEntry false base s)).Contains x →
      out.mem.read x = (squareEntry false base s).mem.read x :=
    square_frame_memory inv.scratch.extent inv.resultExtent result x
  have produced := square_limbs result
  rw [square_result_region p] at produced
  have keptCandidate : readLimbs out.mem (candidateArea c.cpu).base = readLimbs s.mem (candidateArea c.cpu).base := by
    rw [← candidate_before p]
    refine limbs_kept _ _ _ (regionSlice_valid _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide))
      (by change 48 ≤ 48; decide) ?_
    intro x within
    apply noop
    · rw [square_scratch p]
      exact fun inside => regionSlices_disjoint (frame c.cpu) 880 56 944 48 c.frame_valid
        (by decide) (by change 944 + 48 ≤ 1096; decide) x ⟨inside, within⟩
    · rw [square_result_region p]
      exact fun inside => regionSlices_disjoint (frame c.cpu) 944 48 992 48 c.frame_valid
        (by decide) (by change 992 + 48 ≤ 1096; decide) x ⟨within, inside⟩
  refine ⟨result.live, result.returns.trans (square_return p), ?_,
    result.rbp.trans ((square_entry p).savedInput.trans p.savedInput),
    result.rbx.trans ((square_entry p).savedOutput.trans p.savedOutput), ?_, ?_, ?_, ?_⟩
  · rw [result.stack, (square_entry p).stack]
    bv_omega
  · rw [produced]
    exact square_value p code result
  · rw [keptCandidate]
    exact p.value
  · intro x inside
    have notScratch : ¬(Crypto.BlsFpMul.X86_64.StandardCall.scratchRegion (squareEntry false base s)).Contains x := by
      rw [square_scratch p]
      exact fun h => regionSlices_disjoint (frame c.cpu) 880 56 1048 48 c.frame_valid
        (by decide) (by change 1048 + 48 ≤ 1096; decide) x ⟨h, inside⟩
    have notOutput : ¬(Crypto.BlsFpMul.X86_64.StandardCall.resultRegion (squareEntry false base s)).Contains x := by
      rw [square_result_region p]
      exact fun h => regionSlices_disjoint (frame c.cpu) 992 48 1048 48 c.frame_valid
        (by decide) (by change 1048 + 48 ≤ 1096; decide) x ⟨h, inside⟩
    have notLink : ¬(innerReturn c.cpu).Contains x := fun h =>
      regionSlices_disjoint (frame c.cpu) 936 8 1048 48 c.frame_valid
        (by decide) (by change 1048 + 48 ≤ 1096; decide) x ⟨h, inside⟩
    exact (noop x notScratch notOutput).trans ((square_entry_unchanged p x notLink).trans (p.saved x inside))
  · intro x away
    have notScratch : ¬(Crypto.BlsFpMul.X86_64.StandardCall.scratchRegion (squareEntry false base s)).Contains x :=
      fun h => away (square_child_exclusive p x (.inr h))
    have notOutput : ¬(Crypto.BlsFpMul.X86_64.StandardCall.resultRegion (squareEntry false base s)).Contains x :=
      fun h => away (square_child_exclusive p x (.inl h))
    exact (noop x notScratch notOutput).trans
      ((square_entry_unchanged p x (fun h => away (inner_in_frame c h))).trans (p.unchanged x away))
theorem square_adx_done {base : Val} {c : Invocation true base} {s out : Cpu} {answer : Crypto.BlsFpNeg.Words}
    (p : Powered c s) (code : Crypto.BlsFpMul.X86_64.ADX.loaded (multiplyAt true base) (squareEntry true base s))
    (result : Crypto.BlsFpMul.X86_64.ADX.NativeResult (squareEntry true base s) out answer) : Squared c out := by
  let inv := squareADXInvocation p code
  have noop (x : Val) : ¬(Crypto.BlsFpMul.X86_64.ADX.scratchRegion (squareEntry true base s)).Contains x →
      ¬(Crypto.BlsFpMul.X86_64.ADX.resultRegion (squareEntry true base s)).Contains x →
      out.mem.read x = (squareEntry true base s).mem.read x :=
    square_adx_frame_memory inv.scratch.extent inv.resultExtent result x
  have produced := square_adx_limbs result
  rw [adx_square_result_region p] at produced
  have keptCandidate : readLimbs out.mem (candidateArea c.cpu).base = readLimbs s.mem (candidateArea c.cpu).base := by
    rw [← candidate_before p]
    refine limbs_kept _ _ _ (regionSlice_valid _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide))
      (by change 48 ≤ 48; decide) ?_
    intro x within
    apply noop
    · rw [adx_square_scratch p]
      exact fun inside => regionSlices_disjoint (frame c.cpu) 880 56 944 48 c.frame_valid
        (by decide) (by change 944 + 48 ≤ 1096; decide) x ⟨inside, within⟩
    · rw [adx_square_result_region p]
      exact fun inside => regionSlices_disjoint (frame c.cpu) 944 48 992 48 c.frame_valid
        (by decide) (by change 992 + 48 ≤ 1096; decide) x ⟨within, inside⟩
  refine ⟨result.live, result.returns.trans (square_return p), ?_,
    result.rbp.trans ((square_entry p).savedInput.trans p.savedInput),
    result.rbx.trans ((square_entry p).savedOutput.trans p.savedOutput), ?_, ?_, ?_, ?_⟩
  · rw [result.stack, (square_entry p).stack]
    bv_omega
  · rw [produced]
    exact square_adx_value p code result
  · rw [keptCandidate]
    exact p.value
  · intro x inside
    have notScratch : ¬(Crypto.BlsFpMul.X86_64.ADX.scratchRegion (squareEntry true base s)).Contains x := by
      rw [adx_square_scratch p]
      exact fun h => regionSlices_disjoint (frame c.cpu) 880 56 1048 48 c.frame_valid
        (by decide) (by change 1048 + 48 ≤ 1096; decide) x ⟨h, inside⟩
    have notOutput : ¬(Crypto.BlsFpMul.X86_64.ADX.resultRegion (squareEntry true base s)).Contains x := by
      rw [adx_square_result_region p]
      exact fun h => regionSlices_disjoint (frame c.cpu) 992 48 1048 48 c.frame_valid
        (by decide) (by change 1048 + 48 ≤ 1096; decide) x ⟨h, inside⟩
    have notLink : ¬(innerReturn c.cpu).Contains x := fun h =>
      regionSlices_disjoint (frame c.cpu) 936 8 1048 48 c.frame_valid
        (by decide) (by change 1048 + 48 ≤ 1096; decide) x ⟨h, inside⟩
    exact (noop x notScratch notOutput).trans ((square_entry_unchanged p x notLink).trans (p.saved x inside))
  · intro x away
    have notScratch : ¬(Crypto.BlsFpMul.X86_64.ADX.scratchRegion (squareEntry true base s)).Contains x :=
      fun h => away (square_adx_child_exclusive p x (.inr h))
    have notOutput : ¬(Crypto.BlsFpMul.X86_64.ADX.resultRegion (squareEntry true base s)).Contains x :=
      fun h => away (square_adx_child_exclusive p x (.inl h))
    exact (noop x notScratch notOutput).trans
      ((square_entry_unchanged p x (fun h => away (inner_in_frame c h))).trans (p.unchanged x away))
end Crypto.BlsFpSqrt.X86_64.Standard
