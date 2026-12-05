import Proofs.BlsFp12Mul.RISCVStages
import Proofs.BlsFp12Mul.RISCVReturn
import Proofs.BlsFp12Mul.Copy

namespace Crypto.BlsFp12Mul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsFp6Neg (readFp6 fullRegion fp2_bytes_agree)
open Crypto.BlsFp12Conjugate (copied_outside)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy copyLoop)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.AES128CTR.RISCV64 (observations runDecoded run_keeps_register)

structure NativeResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : values out.mem (layout c.cpu).result =
    reference (element c.cpu.mem (layout c.cpu).left) (element c.cpu.mem (layout c.cpu).right)
  returns : out.pc = c.cpu.reg 1#5
  sp : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, ¬(stack c.cpu).Contains p → ¬(whole (layout c.cpu).result).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

structure Transcript (start : CPU) (events : List (List Access)) : Prop where
  trace : ∃ s middle,
    StagesTrace start (captured start) stages middle ∧
    s.pc = start.pc + 158#64 ∧ Pointers start s ∧
    (afterCopy s).pc = start.pc + 188#64 ∧ (afterCopy s).reg 2#5 = (layout start).work ∧
    events = observations capture start ++ (middle ++ (copyTrace s ++ observations leave (afterCopy s)))

private theorem captured_inputs {base : Addr} (c : Invocation base)
    :
    (∀ i, readFp6 (captured c.cpu).mem (coefficientAt (layout c.cpu).left i) =
      readFp6 c.cpu.mem (coefficientAt (layout c.cpu).left i)) ∧
    (∀ i, readFp6 (captured c.cpu).mem (coefficientAt (layout c.cpu).right i) =
      readFp6 c.cpu.mem (coefficientAt (layout c.cpu).right i)) := by
  constructor
  · intro i
    apply fp6_bytes_agree _ _ (coefficient_valid c.leftValid i)
    exact fun p h' => capture_outside c p (fun frameHit => c.stackLeft p
      ⟨spill_inside c p frameHit, coefficient_inside c.leftValid i p h'⟩)
  · intro i
    apply fp6_bytes_agree _ _ (coefficient_valid c.rightValid i)
    exact fun p h' => capture_outside c p (fun frameHit => c.stackRight p
      ⟨spill_inside c p frameHit, coefficient_inside c.rightValid i p h'⟩)

attribute [local irreducible] afterCopy runDecoded

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10500000 in
theorem serial {base : Addr} (c : Invocation base) :
    ∃ out events, Path c.cpu c.cpu events out ∧ NativeResult c out ∧ Transcript c.cpu events := by
  have entry := enter_wrapper c
  have cap := capture_effect c.cpu
  have initialCtx : Context c.cpu c.cpu := ⟨fun _ h => h, c.modulus, c.inverse⟩
  have ctx := initialCtx.after_path c entry (fun p hp =>
    capture_outside c p (fun h => c.stackPool p ⟨spill_inside c p h, hp⟩))
  obtain ⟨left, right⟩ := captured_inputs c
  have can : CanonicalMemory (layout c.cpu) (captured c.cpu).mem [] :=
    ⟨fun i => (left i).symm ▸ c.canonicalLeft i,
      fun i => (right i).symm ▸ c.canonicalRight i, fun _ missing => by cases missing⟩
  obtain ⟨s, middle, body⟩ := run_stages c stages 62 _ [] (entry.keeps_placed c.placed)
    ctx cap.pointers cap.pc can aligned_sites certified_stages fragments.2.1
  have outputLow (p : Addr) (h : (fullRegion (layout c.cpu).result).Contains p) :
      (whole (layout c.cpu).result).Contains p :=
    coefficient_inside c.resultValid 0 p (by simpa [coefficientAt] using h)
  have context := ctx.after_path c body.path (by
    intro p inPool
    apply body.outside p
    · exact fun h => c.stackPool p ⟨child_inside c p h, inPool⟩
    · exact fun h => c.stackPool p ⟨work_inside c p h, inPool⟩
    · exact fun h => c.resultPool p ⟨outputLow p h, inPool⟩)
  have placed := body.path.keeps_placed (entry.keeps_placed c.placed)
  obtain ⟨copied, cm⟩ := copy_result c s body.pointers body.cursor placed context
  have committed : (afterCopy s).mem = commit (layout c.cpu) s.mem := cm.memory
  have copyFrame (p : Addr) (no : ¬(whole (layout c.cpu).result).Contains p) :
      (afterCopy s).mem.cells p = s.mem.cells p := by
    rw [committed]
    exact commit_outside (layout c.cpu) (valid_layout c) s.mem p no
  have ctxEnd := context.after_path c copied (fun p hp =>
    copyFrame p (fun out => c.resultPool p ⟨out, hp⟩))
  have returnPath := leave_wrapper c (copied.keeps_placed placed) ctxEnd cm.pc cm.sp
  have held (p : Addr) (inside : (spillRegion c.cpu).Contains p) :
      (afterCopy s).mem.cells p = (frameMemory c.cpu).cells p := by
    rw [copyFrame p (fun h => c.stackResult p ⟨spill_inside c p inside, h⟩)]
    rw [body.outside p (fun h => spill_child_apart c p ⟨inside, h⟩)
      (fun h => spill_work_apart c p ⟨inside, h⟩)
      (fun h => c.stackResult p ⟨spill_inside c p inside, outputLow p h⟩), cap.memory]
  have fin := return_effect c cm.sp held
  have entire := entry.append (body.path.append (copied.append returnPath))
  have semantic : Flow (layout c.cpu) plan (captured c.cpu).mem s.mem := by
    have stagesMap : stages.map Prod.fst = plan := rfl
    simpa only [stagesMap] using body.flow
  have hm := flow_result (valid_layout c) semantic
  have leftUnchanged : element (captured c.cpu).mem (layout c.cpu).left =
      element c.cpu.mem (layout c.cpu).left := by
    unfold element
    rw [show readFp6 (captured c.cpu).mem (layout c.cpu).left = _ from by simpa [coefficientAt] using left 0]
    have second : readFp6 (captured c.cpu).mem ((layout c.cpu).left + 288#64) =
        readFp6 c.cpu.mem ((layout c.cpu).left + 288#64) := left 1
    rw [second]
  have rightUnchanged : element (captured c.cpu).mem (layout c.cpu).right =
      element c.cpu.mem (layout c.cpu).right := by
    unfold element
    rw [show readFp6 (captured c.cpu).mem (layout c.cpu).right = _ from by simpa [coefficientAt] using right 0]
    have second : readFp6 (captured c.cpu).mem ((layout c.cpu).right + 288#64) =
        readFp6 c.cpu.mem ((layout c.cpu).right + 288#64) := right 1
    rw [second]
  rw [leftUnchanged, rightUnchanged] at hm
  refine ⟨_, _, entire, ⟨?_, fin.returns, fin.stack, fin.saved, ?_, ?_⟩, ?_⟩
  · rw [fin.memory, committed]
    exact (commit_value (valid_layout c) s.mem).trans hm
  · exact ⟨entire.platform c.placed _ (.inl rfl), entire.platform c.placed _ (.inr rfl)⟩
  · intro p stackAway resultAway
    rw [fin.memory, copyFrame p resultAway,
      body.outside p (fun h => stackAway (child_inside c p h)) (fun h => stackAway (work_inside c p h)) (fun h => resultAway (outputLow p h))]
    exact capture_outside c p (fun h => stackAway (spill_inside c p h))
  · exact ⟨s, middle, body.trace, body.cursor, body.pointers, cm.pc, cm.sp, rfl⟩

end Crypto.BlsFp12Mul.RISCV64
