import Proofs.BlsFp2Inverse.RISCVBody
import Proofs.BlsFp2Inverse.RISCVSaved

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations observations_length)
open Crypto.BlsFp2Inverse.ARM64 (valueAt memory_reference memory_frame)
open Crypto.BlsFpNeg (modulus)
open Crypto.HMACSHA256.RISCV64 (aligned_link)

def instructionBound : Nat := enter.length + bodyBound + leave.length

structure SerialResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : outputValue c.cpu out = reference (inputValue c.cpu)
  code : out.reg 10#5 = 0#64
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  link : out.reg 1#5 = c.cpu.reg 1#5
  kept : Kept c.cpu out
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(outputArea (layout c.cpu)).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

theorem initial_ready {base : Addr} (c : Invocation base) : Ready c .squareReal (runDecoded enter c.cpu) := by
  have effects := enter_effect c.cpu
  exact ⟨⟨effects.stack, effects.input, effects.output⟩, (Context.initial c).advance (enter_path c),
    by rw [effects.pc, c.pc]; rfl⟩

theorem start_native {base : Addr} (c : Invocation base) :
    Native c c.cpu (observations enter c.cpu) (runDecoded enter c.cpu) :=
  .segment (i := .wrapper) (Context.initial c) wrapper_sail (enter_path c)

theorem finish_native {base : Addr} {c : Invocation base} {start s : CPU} (body : BodyResult c start s) :
    Native c s (observations leave s) (runDecoded leave s) :=
  .segment (i := .wrapper) body.context wrapper_sail
    (leave_path c body.pc body.context.mapped body.pointers.work body.context.permitted)

theorem serial_result {base : Addr} (c : Invocation base) {s : CPU}
    (body : BodyResult c (runDecoded enter c.cpu) s) : SerialResult c (runDecoded leave s) := by
  have saved := saved_after_body c body.memory
  have link := child_saved_word c saved 0
  have a := child_saved_word c saved 1
  have b := child_saved_word c saved 2
  have sp := body.pointers.work
  rw [saved_base, ← sp] at link a b
  have carries : s.mem.read64 (s.reg 2 + 96#64) = c.cpu.reg 1#5 := by simpa [savedValue] using link
  have old9 : s.mem.read64 (s.reg 2 + 104#64) = c.cpu.reg 9#5 := by
    change s.mem.read64 (s.reg 2 + 96#64 + 8#64) = c.cpu.reg 9#5 at a
    simpa [BitVec.add_assoc] using a
  have old18 : s.mem.read64 (s.reg 2 + 112#64) = c.cpu.reg 18#5 := by
    change s.mem.read64 (s.reg 2 + 96#64 + 16#64) = c.cpu.reg 18#5 at b
    simpa [BitVec.add_assoc] using b
  have back := return_effect s
  have slots := memory_reference (valid_layout c)
    (fun slot tracked p h => nested_apart c slot tracked p h.symm) body.memory
    (inputValue c.cpu) (initial_values c).1 (initial_values c).2 (input_canonical c).1 (input_canonical c).2
  refine ⟨?_, back.output, ?_, ?_, back.link.trans carries, ?_, ?_⟩
  · unfold outputValue
    rw [back.memory]
    change (Crypto.BlsFp2Mul.fieldValue s.mem ((layout c.cpu).output + 0#64),
      Crypto.BlsFp2Mul.fieldValue s.mem ((layout c.cpu).output + 48#64)) = _ at slots
    rw [BitVec.add_zero] at slots
    exact slots
  · rw [back.pc, carries]
    exact aligned_link _ c.returnAligned
  · change (runDecoded leave s).reg 2 = c.cpu.reg 2
    rw [back.stack]
    change s.reg 2#5 + 128#64 = c.cpu.reg 2#5
    rw [sp]
    exact BitVec.sub_add_cancel _ _
  · intro r belongs
    by_cases r9 : r = 9#5
    · subst r
      exact back.reg9.trans old9
    by_cases r18 : r = 18#5
    · subst r
      exact back.reg18.trans old18
    exact (leave_other_reg s r belongs r9 r18).trans
      ((body.kept r belongs).trans (enter_other_reg c.cpu r belongs r9 r18))
  · intro p offStack offResult
    rw [back.memory]
    have retained := memory_frame body.memory p
      (fun site _ hit => (dstOutside c site p hit).elim offResult offStack)
      (fun spill => offStack (nested_inside c p spill))
    rw [(enter_effect c.cpu).memory] at retained
    exact retained.trans (saved_outside c p (fun h => offStack (saved_inside c p h)))
where
  dstOutside (c : Invocation base) (site : Site) (p : Addr)
      (hit : (site.destination.area (layout c.cpu)).Contains p) :
      (outputArea (layout c.cpu)).Contains p ∨ (frame c.cpu).Contains p := by
    have member := slot_inside (valid_layout c) _ (tracked_destination site) p hit
    cases site
    case squareReal => exact .inr (temp_inside c p member)
    case squareImag => exact .inr (temp_inside c p member)
    case invertNorm => exact .inr (temp_inside c p member)
    case imagMagnitude => exact .inr (temp_inside c p member)
    all_goals exact .inl member

theorem paired {base : Addr} (c d : Invocation base) (same : Public c.cpu d.cpu) :
    ∃ outS outT trace, trace.length ≤ instructionBound ∧
      Native c c.cpu trace outS ∧ Native d d.cpu trace outT ∧
      SerialResult c outS ∧ SerialResult d outT := by
  have xS := (initial_values c).1.symm ▸ (input_canonical c).1
  have yS := (initial_values c).2.symm ▸ (input_canonical c).2
  have xT := (initial_values d).1.symm ▸ (input_canonical d).1
  have yT := (initial_values d).2.symm ▸ (input_canonical d).2
  obtain ⟨s, t, body, limit, bS, bT, sFacts, tFacts⟩ := body_pair same
    (initial_ready c) (initial_ready d) xS yS xT yT
  have earlyS := start_native c
  have earlyT := start_native d
  have endS := finish_native sFacts
  have endT := finish_native tFacts
  have endPC := sFacts.pc.trans tFacts.pc.symm
  have endSP : s.reg 2#5 = t.reg 2#5 := sFacts.pointers.work.trans
    ((congrArg Layout.temporary same.layout).trans tFacts.pointers.work.symm)
  rw [← enter_public same] at earlyT
  rw [← leave_public endPC endSP] at endT
  refine ⟨_, _, _, ?_, earlyS.append (bS.append endS), earlyT.append (bT.append endT),
    serial_result c sFacts, serial_result d tFacts⟩
  simp only [List.length_append, observations_length, instructionBound]
  omega

end Crypto.BlsFp2Inverse.RISCV64
