import Proofs.BlsFp12Square.RISCVStages
import Proofs.BlsFp12Square.RISCVReturn

namespace Crypto.BlsFp12Square.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsFp6Neg (readFp6 fullRegion fp2_bytes_agree)
open Crypto.BlsFp12Mul (whole coefficientAt coefficient_inside coefficient_valid fp6_bytes_agree element values)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.AES128CTR.RISCV64 (observations runDecoded run_keeps_register)

structure NativeResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : values out.mem (layout c.cpu).result =
    reference (element c.cpu.mem (layout c.cpu).input)
  returns : out.pc = c.cpu.reg 1#5
  sp : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, ¬(stack c.cpu).Contains p → ¬(whole (layout c.cpu).result).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

structure Transcript (start : CPU) (events : List (List Access)) : Prop where
  trace : ∃ s middle,
    StagesTrace start (captured start) stages middle ∧
    s.pc = start.pc + 154#64 ∧ Pointers start s ∧
    events = observations capture start ++ (middle ++ observations leave s)

private theorem captured_input {base : Addr} (c : Invocation base) (i : Fin 2) :
    readFp6 (captured c.cpu).mem (coefficientAt (layout c.cpu).input i) =
      readFp6 c.cpu.mem (coefficientAt (layout c.cpu).input i) := by
  apply fp6_bytes_agree _ _ (coefficient_valid c.inputValid i)
  exact fun p h => capture_outside c p (fun frameHit => c.stackInput p
    ⟨spill_inside c p frameHit, coefficient_inside c.inputValid i p h⟩)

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
  have stableInput := captured_input c
  have can : CanonicalMemory (layout c.cpu) (captured c.cpu).mem [] true :=
    ⟨fun _ i => (stableInput i).symm ▸ c.canonicalInput i, fun _ missing => by cases missing⟩
  obtain ⟨s, middle, body⟩ := run_stages c stages 60 _ [] true (entry.keeps_placed c.placed)
    ctx cap.pointers cap.pc can aligned_sites certified_stages fragments.2.1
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
  have semantic : Flow (layout c.cpu) plan (captured c.cpu).mem s.mem := by
    have stagesMap : stages.map Prod.fst = plan := rfl
    simpa only [stagesMap] using body.flow
  have hm := semantic.value (valid_layout c)
  have unchanged : element (captured c.cpu).mem (layout c.cpu).input =
      element c.cpu.mem (layout c.cpu).input := by
    unfold element
    have low := stableInput 0
    change readFp6 (captured c.cpu).mem ((layout c.cpu).input + 0#64) =
      readFp6 c.cpu.mem ((layout c.cpu).input + 0#64) at low
    rw [BitVec.add_zero] at low
    have high : readFp6 (captured c.cpu).mem ((layout c.cpu).input + 288#64) =
      readFp6 c.cpu.mem ((layout c.cpu).input + 288#64) := stableInput 1
    rw [low, high]
  rw [unchanged] at hm
  refine ⟨_, _, entire, ⟨?_, fin.returns, fin.stack, fin.saved, ?_, ?_⟩, ?_⟩
  · rw [fin.memory]
    exact hm
  · exact ⟨entire.platform c.placed _ (.inl rfl), entire.platform c.placed _ (.inr rfl)⟩
  · intro p stackAway resultAway
    rw [fin.memory,
      body.outside p (fun h => stackAway (child_inside c p h)) (fun h => stackAway (work_inside c p h)) resultAway]
    exact capture_outside c p (fun h => stackAway (spill_inside c p h))
  · exact ⟨s, middle, body.trace, body.cursor, body.pointers, rfl⟩

end Crypto.BlsFp12Square.RISCV64
