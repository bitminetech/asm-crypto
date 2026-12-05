import Proofs.BlsFp12MulLine.RISCVStages
import Proofs.BlsFp12MulLine.RISCVReturn

namespace Crypto.BlsFp12MulLine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsFp6Neg (readFp2 readFp6 fullRegion fp2_bytes_agree)
open Crypto.BlsFp12Mul (whole coefficientAt coefficient_inside coefficient_valid fp6_bytes_agree element values)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.AES128CTR.RISCV64 (observations runDecoded run_keeps_register)

structure NativeResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : values out.mem (layout c.cpu).accumulator =
    reference (element c.cpu.mem (layout c.cpu).accumulator) (readLine (layout c.cpu) c.cpu.mem)
  returns : out.pc = c.cpu.reg 1#5
  sp : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, ¬(stack c.cpu).Contains p → ¬(layout c.cpu).stateRegion.Contains p →
    out.mem.cells p = c.cpu.mem.cells p

structure Transcript (start : CPU) (events : List (List Access)) : Prop where
  trace : ∃ s middle,
    StagesTrace start (captured start) stages middle ∧
    s.pc = start.pc + 506#64 ∧ Pointers start s ∧
    events = observations capture start ++ (middle ++ observations leave s)

private theorem state_capture {base : Addr} (c : Invocation base)
    (p : Addr)
    (inside : (layout c.cpu).stateRegion.Contains p) :
    (captured c.cpu).mem.cells p = c.cpu.mem.cells p :=
  capture_outside c p (fun frameHit => c.stackState p ⟨spill_inside c p frameHit, inside⟩)

private theorem line_capture {base : Addr} (c : Invocation base)
    (p : Addr)
    (inside : (layout c.cpu).lineRegion.Contains p) :
    (captured c.cpu).mem.cells p = c.cpu.mem.cells p :=
  capture_outside c p (fun frameHit => c.stackLine p ⟨spill_inside c p frameHit, inside⟩)

private theorem captured_pair {base : Addr} (c : Invocation base)
    (a : Operand) (held : ∀ p, (a.cover (layout c.cpu)).Contains p →
      (captured c.cpu).mem.cells p = c.cpu.mem.cells p) :
    readFp2 (captured c.cpu).mem (a.address (layout c.cpu)) = readFp2 c.cpu.mem (a.address (layout c.cpu)) :=
  fp2_bytes_agree _ _ (a.valid (valid_layout c)) fun p hit => held p (a.inside (valid_layout c) p hit)

private theorem captured_value {base : Addr} (c : Invocation base) :
    element (captured c.cpu).mem (layout c.cpu).accumulator = element c.cpu.mem (layout c.cpu).accumulator := by
  have same (i : Fin 2) :
      readFp6 (captured c.cpu).mem ((Fp6Slot.accumulator i).address (layout c.cpu)) =
        readFp6 c.cpu.mem ((Fp6Slot.accumulator i).address (layout c.cpu)) :=
    fp6_bytes_agree _ _ ((Fp6Slot.accumulator i).valid (valid_layout c))
      (fun p hit => state_capture c p ((Fp6Slot.accumulator i).inside (valid_layout c) p hit))
  have low := same 0
  change readFp6 (captured c.cpu).mem ((layout c.cpu).accumulator + 0#64) =
    readFp6 c.cpu.mem ((layout c.cpu).accumulator + 0#64) at low
  rw [BitVec.add_zero] at low
  have high : readFp6 (captured c.cpu).mem ((layout c.cpu).accumulator + 288#64) =
    readFp6 c.cpu.mem ((layout c.cpu).accumulator + 288#64) := same 1
  unfold element
  rw [low, high]

private theorem captured_line {base : Addr} (c : Invocation base) :
    readLine (layout c.cpu) (captured c.cpu).mem = readLine (layout c.cpu) c.cpu.mem := by
  have same (i : Fin 3) := captured_pair c (.line i) (line_capture c)
  have low := same 0
  change readFp2 (captured c.cpu).mem ((layout c.cpu).line + 0#64) =
    readFp2 c.cpu.mem ((layout c.cpu).line + 0#64) at low
  rw [BitVec.add_zero] at low
  have mid : readFp2 (captured c.cpu).mem ((layout c.cpu).line + 96#64) =
    readFp2 c.cpu.mem ((layout c.cpu).line + 96#64) := same 1
  have high : readFp2 (captured c.cpu).mem ((layout c.cpu).line + 192#64) =
    readFp2 c.cpu.mem ((layout c.cpu).line + 192#64) := same 2
  unfold readLine
  rw [low, mid, high]

private theorem initial_canonical {base : Addr} (c : Invocation base) :
    Canonical (layout c.cpu) (captured c.cpu).mem [] := by
  intro a ready
  cases a with
  | line i =>
    rw [captured_pair c (.line i) (line_capture c)]
    exact c.lineCanonical i
  | writable d =>
    cases d with
    | accumulator i =>
      rw [captured_pair c (.writable (.accumulator i)) (state_capture c)]
      exact c.stateCanonical i
    | scratch i => cases ready

attribute [local irreducible] runDecoded

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10500000 in
theorem serial {base : Addr} (c : Invocation base) :
    ∃ out events, Path c.cpu c.cpu events out ∧ NativeResult c out ∧ Transcript c.cpu events := by
  have entry := enter_wrapper c
  have cap := capture_effect c.cpu
  have initialCtx : Context c.cpu c.cpu := ⟨fun _ h => h, c.modulus, c.inverse⟩
  have ctx := initialCtx.after_path c entry (fun p hp =>
    capture_outside c p (fun h => c.stackPool p ⟨spill_inside c p h, hp⟩))
  have can := initial_canonical c
  obtain ⟨s, middle, body⟩ := run_stages c stages 60 _ [] (entry.keeps_placed c.placed)
    ctx cap.pointers cap.pc can aligned_sites stages_initialized fragments.2.1
  have context := ctx.after_path c body.path (by
    intro p inPool
    apply body.outside p
    · exact fun h => c.stackPool p ⟨child_inside c p h, inPool⟩
    · exact fun h => c.stackPool p ⟨work_inside c p h, inPool⟩
    · exact fun h => c.statePool p ⟨h, inPool⟩)
  have placed := body.path.keeps_placed (entry.keeps_placed c.placed)
  have returnPath := leave_wrapper c placed context body.cursor body.pointers.work
  have held (p : Addr) (inside : (spillRegion c.cpu).Contains p) :
      s.mem.cells p = (frameMemory c.cpu).cells p := by
    rw [body.outside p (fun h => spill_child_apart c p ⟨inside, h⟩)
      (fun h => spill_work_apart c p ⟨inside, h⟩)
      (fun h => c.stackState p ⟨spill_inside c p inside, h⟩), cap.memory]
  have fin := return_effect c body.pointers.work held
  have entire := entry.append (body.path.append returnPath)
  have semantic : Flow (layout c.cpu) plan (captured c.cpu).mem s.mem := by
    have stagesMap : stages.map Prod.fst = plan := rfl
    simpa only [stagesMap] using body.flow
  have hm := semantic.value (valid_layout c) can
  rw [captured_value c, captured_line c] at hm
  refine ⟨_, _, entire, ⟨?_, fin.returns, fin.stack, fin.saved, ?_, ?_⟩, ?_⟩
  · rw [fin.memory]
    exact hm
  · exact ⟨entire.platform c.placed _ (.inl rfl), entire.platform c.placed _ (.inr rfl)⟩
  · intro p stackAway resultAway
    rw [fin.memory,
      body.outside p (fun h => stackAway (child_inside c p h)) (fun h => stackAway (work_inside c p h)) resultAway]
    exact capture_outside c p (fun h => stackAway (spill_inside c p h))
  · exact ⟨s, middle, body.trace, body.cursor, body.pointers, rfl⟩

end Crypto.BlsFp12MulLine.RISCV64
