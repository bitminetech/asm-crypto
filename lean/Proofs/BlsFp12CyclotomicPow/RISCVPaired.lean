import Proofs.BlsFp12CyclotomicPow.RISCVRoundPublic
import Proofs.BlsFp12CyclotomicPow.RISCVBoundaryPublic
import Proofs.BlsFp12CyclotomicPow.RISCVSerial
import Proofs.BlsFp12CyclotomicPow.RISCVPlatform

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp12Mul (values fromFp12)

theorem seek_length (start : Addr) (top n : Nat) : (seekEvents start top n).length ≤ 4 * n + 2 := by
  induction n with
  | zero => simp [seekEvents, probeEvents]
  | succ n ih =>
    simp only [seekEvents]
    split
    · simp only [List.length_append, probeEvents, backEvents, List.length_cons, List.length_nil]
      omega
    · simp only [probeEvents, List.length_cons, List.length_nil]
      omega

def topBound : Nat := 257 + 63 * roundBound

def bodyBound : Nat := zeroArgs.length + 6 * copyCycle.length + zeroTailArgs.length + 66 * zeroCycle.length +
  positiveArgs.length + 72 * copyCycle.length + topBound

def traceBound : Nat := capture.length + 1 + bodyBound + restoreFrame.length

private theorem top_length (s : CPU) : (topEvents s).length ≤ 257 := by
  have count := seek_length s.pc (topBit (exponent s)) 63
  simp only [topEvents, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem paired_top {baseA baseB : Addr} (a : Invocation baseA) (b : Invocation baseB)
    (same : SamePublic a.cpu b.cpu) (s t : CPU)
    (seedA : PositiveResult a.cpu s) (seedB : PositiveResult b.cpu t) (nonzero : exponent a.cpu ≠ 0#64) :
    ∃ x y events, Path a.cpu s events x ∧ Path b.cpu t events y ∧
      LoopDone a.cpu x ∧ LoopDone b.cpu y ∧ events.length ≤ topBound := by
  have nzB : exponent b.cpu ≠ 0#64 := by rwa [← same.exponentValue]
  obtain ⟨x, pathA, endA, headA⟩ := run_top a s seedA nonzero
  obtain ⟨y, pathB, endB, headB⟩ := run_top b t seedB nzB
  have trace : topEvents b.cpu = topEvents a.cpu := by simp only [topEvents, same.pc, same.exponentValue]
  rw [trace] at pathB
  have topEq : topBit (exponent b.cpu) = topBit (exponent a.cpu) := congrArg topBit same.exponentValue.symm
  have limit := top_in_word (exponent a.cpu) nonzero
  cases idx : topBit (exponent a.cpu) with
  | zero => exact ⟨x, y, _, pathA, pathB, endA idx, endB (topEq.trans idx),
      (top_length a.cpu).trans (Nat.le_add_right _ _)⟩
  | succ i =>
    obtain ⟨u, v, _, tailA, tailB, doneA, doneB, count⟩ :=
      paired_low_bits a b same x y i (by omega) (headA i idx) (headB i (topEq.trans idx))
    refine ⟨u, v, _, pathA.append tailA, pathB.append tailB, doneA, doneB, ?_⟩
    rw [List.length_append]
    exact Nat.add_le_add (top_length _) (count.trans (Nat.mul_le_mul_right _ (by omega)))

private structure BeforeReturn (start out : CPU) : Prop where
  context : Context start out
  sp : out.reg 2#5 = (savedArea start).base
  pc : out.pc = start.pc + (if exponent start = 0#64 then 0x5e#64 else 0xd0#64)
  value : values out.mem (resultRegion start).base = fromFp12 (baseValue start ^ (exponent start).toNat)

private theorem paired_body {baseA baseB : Addr} (a : Invocation baseA) (b : Invocation baseB)
    (same : SamePublic a.cpu b.cpu) (s t : CPU)
    (left : Running a.cpu s) (right : Running b.cpu t)
    (pcA : s.pc = a.cpu.pc + (if exponent a.cpu = 0#64 then 0x28#64 else 0x7c#64))
    (pcB : t.pc = b.cpu.pc + (if exponent b.cpu = 0#64 then 0x28#64 else 0x7c#64)) :
    ∃ x y events, Path a.cpu s events x ∧ Path b.cpu t events y ∧
      BeforeReturn a.cpu x ∧ BeforeReturn b.cpu y ∧ events.length ≤ bodyBound := by
  have pc : s.pc = t.pc := by rw [pcA, pcB, same.pc, same.exponentValue]
  by_cases zeroA : exponent a.cpu = 0#64
  · have zeroB : exponent b.cpu = 0#64 := same.exponentValue.symm.trans zeroA
    rw [if_pos zeroA] at pcA
    rw [if_pos zeroB] at pcB
    obtain ⟨x, runA, doneA⟩ := zero_seed a s left pcA
    obtain ⟨y, runB, doneB⟩ := zero_seed b t right pcB
    rw [← zero_public same pc left right] at runB
    refine ⟨x, y, _, runA, runB,
      ⟨doneA.context, doneA.stack, by simpa only [zeroA, if_pos rfl] using doneA.pc,
        by simpa [zeroA] using doneA.value⟩,
      ⟨doneB.context, doneB.stack, by simpa only [zeroB, if_pos rfl] using doneB.pc,
        by simpa [zeroB] using doneB.value⟩, ?_⟩
    simp only [zeroSeedObservations, List.length_append, observations_length, loopObservations_length, bodyBound]
    omega
  · have nzB : exponent b.cpu ≠ 0#64 := by rwa [← same.exponentValue]
    rw [if_neg zeroA] at pcA
    rw [if_neg nzB] at pcB
    obtain ⟨seedX, runA, seedA⟩ := positive_seed a s left pcA
    obtain ⟨seedY, runB, seedB⟩ := positive_seed b t right pcB
    rw [← positive_public same pc left right] at runB
    obtain ⟨x, y, _, tailA, tailB, doneA, doneB, count⟩ :=
      paired_top a b same seedX seedY seedA seedB zeroA
    refine ⟨x, y, _, runA.append tailA, runB.append tailB,
      ⟨doneA.state.context, doneA.state.pointers.sp, by simpa only [if_neg zeroA] using doneA.pc, doneA.value⟩,
      ⟨doneB.state.context, doneB.state.pointers.sp, by simpa only [if_neg nzB] using doneB.pc, doneB.value⟩, ?_⟩
    simp only [List.length_append, observations_length, loopObservations_length, bodyBound]
    omega

private theorem close_return {base : Addr} (c : Invocation base) (s : CPU) (before : BeforeReturn c.cpu s)
    {events : List (List Access)} (arrived : Path c.cpu c.cpu events s) :
    Path c.cpu c.cpu (events ++ observations restoreFrame s) (execute restoreFrame s) ∧
      NativeResult c (execute restoreFrame s) := by
  have atReturn : s.pc = c.cpu.pc + 0x5e#64 ∨ s.pc = c.cpu.pc + 0xd0#64 := by
    by_cases zero : exponent c.cpu = 0#64
    · exact .inl (by simpa only [if_pos zero] using before.pc)
    · exact .inr (by simpa only [if_neg zero] using before.pc)
  obtain ⟨path, result⟩ := return_run c s before.context before.sp atReturn
  refine ⟨arrived.append path, ⟨?_, result.pc, result.sp, result.saved, ?_⟩⟩
  · rw [result.memory, before.value]
    rfl
  · intro p noStack noResult
    rw [result.memory]
    exact before.context.outside p noStack noResult

theorem paired {baseA baseB : Addr} (a : Invocation baseA) (b : Invocation baseB) (same : SamePublic a.cpu b.cpu) :
    ∃ x y events, Path a.cpu a.cpu events x ∧ Path b.cpu b.cpu events y ∧
      NativeResult a x ∧ NativeResult b y ∧ events.length ≤ traceBound := by
  obtain ⟨enteredA, ptrA, capA, ctxA⟩ := capture_run a
  obtain ⟨enteredB, ptrB, capB, ctxB⟩ := capture_run b
  rw [← capture_public same] at enteredB
  obtain ⟨testedA, readyA, memA, pcA⟩ := branch_run a _ ctxA capA ptrA
  obtain ⟨testedB, readyB, memB, pcB⟩ := branch_run b _ ctxB capB ptrB
  rw [← same.pc] at testedB
  obtain ⟨x, y, _, pathA, pathB, endA, endB, count⟩ :=
    paired_body a b same _ _ ⟨memA, readyA⟩ ⟨memB, readyB⟩ pcA pcB
  obtain ⟨allA, resultA⟩ := close_return a x endA (enteredA.append (testedA.append pathA))
  obtain ⟨allB, resultB⟩ := close_return b y endB (enteredB.append (testedB.append pathB))
  have tailPC : x.pc = y.pc := by rw [endA.pc, endB.pc, same.pc, same.exponentValue]
  have tailSP : x.reg 2#5 = y.reg 2#5 := by rw [endA.sp, endB.sp, savedArea_base, savedArea_base, same.stack]
  rw [← return_public tailPC tailSP] at allB
  refine ⟨_, _, _, allA, allB, resultA, resultB, ?_⟩
  simp only [List.length_append, observations_length, List.length_cons, List.length_nil, traceBound]
  omega

end Crypto.BlsFp12CyclotomicPow.RISCV64
