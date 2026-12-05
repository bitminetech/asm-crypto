import Proofs.BlsFp12CyclotomicPow.X86RoundPublic
import Proofs.BlsFp12CyclotomicPow.X86BoundaryPublic
import Proofs.BlsFp12CyclotomicPow.X86Serial

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Mul (values fromFp12)

def topBound : Nat := 3 + 63 * roundBound

def bodyBound : Nat := initZero.length + initPositive.length + topBound

def traceBound : Nat := capture.length + 2 + bodyBound + release.length

private theorem paired_top {baseA baseB : Val} (a : Invocation baseA) (b : Invocation baseB)
    (same : SamePublic a.cpu b.cpu) (s t : Cpu)
    (seedA : PositiveResult a.cpu s) (seedB : PositiveResult b.cpu t) (nonzero : exponent a.cpu ≠ 0#64) :
    ∃ x y events, Path a.cpu a.authority s events x ∧ Path b.cpu b.authority t events y ∧
      LoopDone a.cpu x ∧ LoopDone b.cpu y ∧ events.length ≤ topBound := by
  have nzB : exponent b.cpu ≠ 0#64 := by rwa [← same.exponentValue]
  obtain ⟨x, pathA, endA, headA⟩ := run_top a s seedA nonzero
  obtain ⟨y, pathB, endB, headB⟩ := run_top b t seedB nzB
  have trace : topEvents b.cpu = topEvents a.cpu := by simp [topEvents, same.pc]
  rw [trace] at pathB
  have topEq : topBit (exponent b.cpu) = topBit (exponent a.cpu) := congrArg topBit same.exponentValue.symm
  have limit := top_in_word (exponent a.cpu) nonzero
  cases idx : topBit (exponent a.cpu) with
  | zero => exact ⟨x, y, _, pathA, pathB, endA idx, endB (topEq.trans idx), by simp [topEvents, topBound]⟩
  | succ i =>
    obtain ⟨u, v, _, tailA, tailB, doneA, doneB, count⟩ :=
      paired_low_bits a b same x y i (by omega) (headA i idx) (headB i (topEq.trans idx))
    refine ⟨u, v, _, pathA.append tailA, pathB.append tailB, doneA, doneB, ?_⟩
    rw [List.length_append]
    exact Nat.add_le_add (by rfl) (count.trans (Nat.mul_le_mul_right _ (by omega)))

private structure BeforeReturn (start out : Cpu) : Prop where
  context : Context start out
  sp : out.regs.get .rsp = start.regs.get .rsp - 56#64
  live : out.ms = none
  pc : out.rip = start.rip + (if exponent start = 0#64 then 0x22c#64 else 0x669#64)
  value : values (byteView out.mem) (resultRegion start).base = fromFp12 (baseValue start ^ (exponent start).toNat)

private theorem paired_body {baseA baseB : Val} (a : Invocation baseA) (b : Invocation baseB)
    (same : SamePublic a.cpu b.cpu) (s t : Cpu)
    (left : Running a.cpu s) (right : Running b.cpu t)
    (pcA : s.rip = a.cpu.rip + (if exponent a.cpu = 0#64 then 0x20#64 else 0x23b#64))
    (pcB : t.rip = b.cpu.rip + (if exponent b.cpu = 0#64 then 0x20#64 else 0x23b#64)) :
    ∃ x y events, Path a.cpu a.authority s events x ∧ Path b.cpu b.authority t events y ∧
      BeforeReturn a.cpu x ∧ BeforeReturn b.cpu y ∧ events.length ≤ bodyBound := by
  have pc : s.rip = t.rip := by rw [pcA, pcB, same.pc, same.exponentValue]
  by_cases zeroA : exponent a.cpu = 0#64
  · have zeroB : exponent b.cpu = 0#64 := same.exponentValue.symm.trans zeroA
    rw [if_pos zeroA] at pcA
    rw [if_pos zeroB] at pcB
    obtain ⟨runA, doneA⟩ := zero_run a s left.context left.pointers left.live pcA
    obtain ⟨runB, doneB⟩ := zero_run b t right.context right.pointers right.live pcB
    rw [← zero_public same pc left right] at runB
    refine ⟨_, _, _, runA, runB,
      ⟨doneA.context, doneA.stack, doneA.live, by simpa only [zeroA, if_pos rfl] using doneA.pc,
        by simpa [zeroA] using doneA.value⟩,
      ⟨doneB.context, doneB.stack, doneB.live, by simpa only [zeroB, if_pos rfl] using doneB.pc,
        by simpa [zeroB] using doneB.value⟩, ?_⟩
    simp only [observations_length, bodyBound]
    omega
  · have nzB : exponent b.cpu ≠ 0#64 := by rwa [← same.exponentValue]
    rw [if_neg zeroA] at pcA
    rw [if_neg nzB] at pcB
    obtain ⟨runA, seedA⟩ := positive_run a s left pcA
    obtain ⟨runB, seedB⟩ := positive_run b t right pcB
    rw [← positive_public same pc left right] at runB
    obtain ⟨x, y, _, tailA, tailB, doneA, doneB, count⟩ :=
      paired_top a b same _ _ seedA seedB zeroA
    refine ⟨x, y, _, runA.append tailA, runB.append tailB,
      ⟨doneA.state.context, doneA.state.pointers.stack, doneA.state.live,
        by simpa only [if_neg zeroA] using doneA.pc, doneA.value⟩,
      ⟨doneB.state.context, doneB.state.pointers.stack, doneB.state.live,
        by simpa only [if_neg nzB] using doneB.pc, doneB.value⟩, ?_⟩
    simp only [List.length_append, observations_length, bodyBound]
    omega

private theorem finish {base : Val} (c : Invocation base) (s : Cpu) (before : BeforeReturn c.cpu s)
    {events : List Event} (arrived : Path c.cpu c.authority c.cpu events s) :
    Path c.cpu c.authority c.cpu (events ++ observations release s) (execute release s) ∧
      NativeResult c (execute release s) := by
  have atReturn : s.rip = c.cpu.rip + 0x22c#64 ∨ s.rip = c.cpu.rip + 0x669#64 := by
    by_cases zero : exponent c.cpu = 0#64
    · exact .inl (by simpa only [if_pos zero] using before.pc)
    · exact .inr (by simpa only [if_neg zero] using before.pc)
  obtain ⟨path, result⟩ := return_run_at c
    ⟨before.sp, before.live, before.context.link c, before.context.saved⟩ (before.context.placed c) atReturn
  have all := arrived.append path
  refine ⟨all, ⟨?_, result.pc, result.live, result.sp, result.saved, all.platform, ?_⟩⟩
  · rw [result.memory, before.value]
    rfl
  · intro p noStack noResult
    rw [result.memory]
    exact before.context.outside p noStack noResult

theorem paired {baseA baseB : Val} (a : Invocation baseA) (b : Invocation baseB) (same : SamePublic a.cpu b.cpu) :
    ∃ x y events, Path a.cpu a.authority a.cpu events x ∧ Path b.cpu b.authority b.cpu events y ∧
      NativeResult a x ∧ NativeResult b y ∧ events.length ≤ traceBound := by
  obtain ⟨enteredA, placedA, capturedA⟩ := capture_run a
  obtain ⟨enteredB, placedB, capturedB⟩ := capture_run b
  rw [← capture_public same a.live b.live] at enteredB
  obtain ⟨testedA, _, ptrA, liveA, memA, pcA⟩ := dispatch_run a capturedA placedA
  obtain ⟨testedB, _, ptrB, liveB, memB, pcB⟩ := dispatch_run b capturedB placedB
  rw [← same.pc] at testedB
  let s := execute dispatch (captureState a.cpu)
  let t := execute dispatch (captureState b.cpu)
  have readyA : Running a.cpu s := ⟨(initialContext a _ capturedA.memory).of_mem_eq memA, liveA, ptrA⟩
  have readyB : Running b.cpu t := ⟨(initialContext b _ capturedB.memory).of_mem_eq memB, liveB, ptrB⟩
  obtain ⟨x, y, _, pathA, pathB, endA, endB, count⟩ := paired_body a b same s t readyA readyB pcA pcB
  obtain ⟨allA, resultA⟩ := finish a x endA (enteredA.append (testedA.append pathA))
  obtain ⟨allB, resultB⟩ := finish b y endB (enteredB.append (testedB.append pathB))
  have tailPC : x.rip = y.rip := by rw [endA.pc, endB.pc, same.pc, same.exponentValue]
  have tailSP : x.regs.get .rsp = y.regs.get .rsp := by rw [endA.sp, endB.sp, same.stack]
  rw [← return_public tailPC tailSP endA.live endB.live] at allB
  refine ⟨_, _, _, allA, allB, resultA, resultB, ?_⟩
  simp only [List.length_append, observations_length, List.length_cons, List.length_nil, traceBound]
  omega

end Crypto.BlsFp12CyclotomicPow.X86_64
