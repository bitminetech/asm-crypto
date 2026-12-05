import Proofs.BlsFp12CyclotomicSquare.RISCVStages
import Proofs.BlsFp12CyclotomicSquare.RISCVReturn
import Proofs.BlsFp12CyclotomicSquare.RISCVPlatform
import Proofs.BlsFp12CyclotomicSquare.ARMSerial

namespace Crypto.BlsFp12CyclotomicSquare.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsFp12CyclotomicSquare.ARM64 (entryValue Realizes entry_realizes output_values)
open Crypto.BlsFp6Neg (readFp2 readFp6 fullRegion fp2_bytes_agree)
open Crypto.BlsFp12Mul (whole coefficientAt coefficient_inside coefficient_valid fp6_bytes_agree element values)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.AES128CTR.RISCV64 (observations runDecoded run_keeps_register)

structure NativeResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : ∀ i, (readFp2 out.mem ((Destination.output i).address (layout c.cpu))).values =
    Crypto.BlsFp6Mul.fromFp2 (coefficients (reference (entryValue (layout c.cpu) c.cpu.mem)) i)
  returns : out.pc = c.cpu.reg 1#5
  sp : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, ¬(stack c.cpu).Contains p → ¬(layout c.cpu).resultRegion.Contains p →
    out.mem.cells p = c.cpu.mem.cells p

structure Transcript (start : CPU) (events : List (List Access)) : Prop where
  trace : ∃ s middle,
    StagesTrace start (captured start) stages middle ∧
    s.pc = start.pc + 556#64 ∧ Pointers start s ∧
    events = observations capture start ++ (middle ++ observations leave s)

private theorem captured_pair {base : Addr} (c : Invocation base) (i : Fin 6) :
    readFp2 (captured c.cpu).mem ((Operand.input i).address (layout c.cpu)) =
      readFp2 c.cpu.mem ((Operand.input i).address (layout c.cpu)) := by
  apply fp2_bytes_agree _ _
  · rw [Operand.fp2Region_address]
    exact (Operand.input i).valid (valid_layout c)
  · intro p inside
    rw [Operand.fp2Region_address] at inside
    exact capture_outside c p (fun saved => c.stackInput p
      ⟨spill_inside c p saved, (Operand.input i).inside (valid_layout c) p inside⟩)

private theorem initial_values {base : Addr} (c : Invocation base) :
    Realizes (layout c.cpu) (captured c.cpu).mem
      (initialValues (layout c.cpu).inPlace (entryValue (layout c.cpu) c.cpu.mem)) := by
  have entry := entry_realizes (layout c.cpu) c.cpu.mem c.inputCanonical
  refine ⟨entry.mode, ?_, ?_, ?_⟩
  · intro i
    rw [captured_pair c]
    exact entry.input i
  · intro i a h
    cases h
  · intro i a h
    cases h

attribute [local irreducible] runDecoded

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10500000 in
theorem serial {base : Addr} (c : Invocation base)
    (member : InSubgroup (entryValue (layout c.cpu) c.cpu.mem)) :
    ∃ out events, Path c.cpu c.cpu events out ∧ NativeResult c out ∧ Transcript c.cpu events := by
  have entry := enter_wrapper c
  have cap := capture_effect c.cpu
  have initialCtx : Context c.cpu c.cpu := ⟨fun _ h => h, c.modulus, c.inverse⟩
  have ctx := initialCtx.after_path c entry (fun p hp =>
    capture_outside c p (fun h => c.stackPool p ⟨spill_inside c p h, hp⟩))
  let input := entryValue (layout c.cpu) c.cpu.mem
  let values := initialValues (layout c.cpu).inPlace input
  have answer := plan_coefficient_square (layout c.cpu).inPlace input
  rw [coefficient_square_correct input member] at answer
  have evaluated : ∃ final, runPlan values plan = some final ∧ final.result = some (reference input) := by
    change (runPlan values plan).bind Values.result = _ at answer
    cases found : runPlan values plan with
    | none => rw [found] at answer; cases answer
    | some final =>
      refine ⟨final, rfl, ?_⟩
      simp only [found, Option.bind_some] at answer
      exact answer
  obtain ⟨final, planEval, finalValue⟩ := evaluated
  have bodyEval : runPlan values (stages.map Prod.fst) = some final := planEval
  obtain ⟨s, middle, body⟩ := run_stages c stages 60 _ values final (entry.keeps_placed c.placed)
    ctx cap.pointers cap.pc (initial_values c) aligned_sites bodyEval fragments.2.1
  have context := ctx.after_path c body.path (by
    intro p inPool
    apply body.outside p
    · exact fun h => c.stackPool p ⟨child_inside c p h, inPool⟩
    · exact fun h => c.stackPool p ⟨work_inside c p h, inPool⟩
    · exact fun h => c.resultPool p ⟨h, inPool⟩)
  have placed := body.path.keeps_placed (entry.keeps_placed c.placed)
  have returnPath := leave_wrapper c placed context body.cursor body.pointers.work
  have held (p : Addr) (inside : (spillRegion c.cpu).Contains p) :
      s.mem.cells p = (frameMemory c.cpu).cells p := by
    rw [body.outside p (fun h => spill_child_apart c p ⟨inside, h⟩)
      (fun h => spill_work_apart c p ⟨inside, h⟩)
      (fun h => c.stackResult p ⟨spill_inside c p inside, h⟩), cap.memory]
  have fin := return_effect c body.pointers.work held
  have entire := entry.append (body.path.append returnPath)
  refine ⟨_, _, entire, ⟨?_, fin.returns, fin.stack, fin.saved, ?_, ?_⟩, ?_⟩
  · intro i
    rw [fin.memory]
    exact output_values body.values finalValue i
  · exact ⟨entire.platform c.placed _ (.inl rfl), entire.platform c.placed _ (.inr rfl)⟩
  · intro p stackAway resultAway
    rw [fin.memory,
      body.outside p (fun h => stackAway (child_inside c p h)) (fun h => stackAway (work_inside c p h)) resultAway]
    exact capture_outside c p (fun h => stackAway (spill_inside c p h))
  · exact ⟨s, middle, body.trace, body.cursor, body.pointers, rfl⟩

end Crypto.BlsFp12CyclotomicSquare.RISCV64
