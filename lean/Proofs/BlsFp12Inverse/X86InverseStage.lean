import Proofs.BlsFp12Inverse.X86ChildSupport
import Proofs.BlsFp12Inverse.X86Inverse

namespace Crypto.BlsFp12Inverse.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.BlsFp6Neg (readFp6)

private theorem inverse_result {base : Val} (c : Invocation base) {s t : Cpu} {off : Nat} {events}
    (entry : Entered c.cpu s inverseSite off) (ctx : Context c.cpu s)
    (member : (inverseSite, off) ∈ stages)
    (can : (coefficients (layout c.cpu) (byteView s.mem) .scratch 0).canonical)
    (path : BlsFp6Inverse.X86_64.Path s (inverseAuthority c s) s events t)
    (result : BlsFp6Inverse.X86_64.SerialResult (inverse_invocation c entry ctx member can) t) :
    ChildResult c s t inverseSite events := by
  have subset : BlsFp6Mul.X86_64.Subset (inverseAuthority c s) c.authority :=
    ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
  have whole : Path c.cpu c.authority s events t := by
    simpa only [List.append_nil] using Path.inverse entry.pc (fp6_inverse_weaken subset path) (.nil _)
  refine ⟨whole, ⟨?_, ?_⟩, result.returns, result.stack, result.live, result.saved⟩
  · have value := result.value
    change (readFp6 (byteView t.mem) (s.regs.get .rsi)).values =
      BlsFp6Inverse.reference (readFp6 (byteView s.mem) (s.regs.get .rdi)).bytes at value
    rw [inverse_input entry, inverse_output entry] at value
    exact value
  · intro p childAway outputAway
    apply congrArg (fun value => some (none, value))
    apply result.frame p
    · exact fun h => childAway (inverse_stack_in_child c entry p h)
    · change ¬(⟨s.regs.get .rsi, 288⟩ : Region).Contains p
      rw [inverse_output entry]
      exact outputAway

private theorem pair_invocations {base base' : Val} (fixed : base = base')
    (one : BlsFp6Inverse.X86_64.Invocation base) (two : BlsFp6Inverse.X86_64.Invocation base')
    (same : BlsFp6Inverse.X86_64.Public one.cpu two.cpu) :
    ∃ outL outR trace, trace.length ≤ BlsFp6Inverse.X86_64.instructionBound ∧
      BlsFp6Inverse.X86_64.Path one.cpu one.authority one.cpu trace outL ∧
      BlsFp6Inverse.X86_64.Path two.cpu two.authority two.cpu trace outR ∧
      BlsFp6Inverse.X86_64.SerialResult one outL ∧ BlsFp6Inverse.X86_64.SerialResult two outR := by
  cases fixed
  exact BlsFp6Inverse.X86_64.paired one two same

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem inverse_pair {base : Val} (c d : Invocation base) {s t : Cpu} {off : Nat}
    (left : Entered c.cpu s inverseSite off) (right : Entered d.cpu t inverseSite off)
    (ctxL : Context c.cpu s) (ctxR : Context d.cpu t) (member : (inverseSite, off) ∈ stages)
    (canonL : (coefficients (layout c.cpu) (byteView s.mem) .scratch 0).canonical)
    (canonR : (coefficients (layout d.cpu) (byteView t.mem) .scratch 0).canonical)
    (samePC : c.cpu.rip = d.cpu.rip) (sameLayout : layout c.cpu = layout d.cpu) :
    ∃ outL outR events, events.length ≤ BlsFp6Inverse.X86_64.instructionBound ∧
      ChildResult c s outL inverseSite events ∧ ChildResult d t outR inverseSite events := by
  have fixed : inverseBase c.cpu = inverseBase d.cpu :=
    congrArg (fun p => p + BitVec.ofInt 64 x86InverseDelta) samePC
  let one := inverse_invocation c left ctxL member canonL
  let two := inverse_invocation d right ctxR member canonR
  have same : BlsFp6Inverse.X86_64.Public s t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change s.regs.get .rdi = t.regs.get .rdi
      rw [inverse_input left, inverse_input right, sameLayout]
    · change s.regs.get .rsi = t.regs.get .rsi
      rw [inverse_output left, inverse_output right, sameLayout]
    · change s.regs.get .rsp = t.regs.get .rsp
      rw [left.sp, right.sp, sameLayout]
    · change s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)
      rw [left.continuation, right.continuation, samePC]
  obtain ⟨outL, outR, events, bound, walkL, walkR, rL, rR⟩ := pair_invocations fixed one two same
  exact ⟨outL, outR, events, bound, inverse_result c left ctxL member canonL walkL rL,
    inverse_result d right ctxR member canonR walkR rR⟩

end Crypto.BlsFp12Inverse.X86_64
