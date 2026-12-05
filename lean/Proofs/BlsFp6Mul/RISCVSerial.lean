import Proofs.BlsFp6Mul.RISCVChild
import Proofs.BlsFp6Mul.RISCVReturn
import Proofs.BlsFp6Mul.Commit

namespace Crypto.BlsFp6Mul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsFp6Neg (readFp6 fullRegion fp2_bytes_agree)
open Crypto.BlsFp12Conjugate (copied_outside)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy copyLoop)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.AES128CTR.RISCV64 (observations runDecoded run_keeps_register)

structure NativeResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : (readFp6 out.mem (layout c.cpu).result).values =
    ethlibReference (readFp6 c.cpu.mem (layout c.cpu).left).bytes
      (readFp6 c.cpu.mem (layout c.cpu).right).bytes
  returns : out.pc = c.cpu.reg 1#5
  sp : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, ¬(stack c.cpu).Contains p → ¬(fullRegion (layout c.cpu).result).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

structure Transcript (start : CPU) (events : List (List Access)) : Prop where
  trace : ∃ s middle,
    StagesTrace ChildTrace start (captured start) stages middle ∧
    s.pc = start.pc + 312#64 ∧ Pointers start s ∧
    (afterCopy s).pc = start.pc + 340#64 ∧ (afterCopy s).reg 2#5 = (layout start).work ∧
    events = observations capture start ++ (middle ++ (copyTrace s ++ observations leave (afterCopy s)))

private theorem inputs {base : Addr} (c : Invocation base) :
    (∀ i, read (layout c.cpu) (captured c.cpu).mem (.left i) =
      coefficients (readFp6 c.cpu.mem (layout c.cpu).left).bytes i) ∧
    (∀ i, read (layout c.cpu) (captured c.cpu).mem (.right i) =
      coefficients (readFp6 c.cpu.mem (layout c.cpu).right).bytes i) := by
  have kept (op : Operand) (avoid : ∀ p, (BlsFp6Neg.fp2Region (op.resolve (layout c.cpu))).Contains p →
      ¬(spillRegion c.cpu).Contains p) :
      read (layout c.cpu) (captured c.cpu).mem op = read (layout c.cpu) c.cpu.mem op := by
    apply congrArg BlsFp2Add.Coefficients.values
    exact fp2_bytes_agree _ _ (operand_valid (valid_layout c) op) (fun p z => capture_outside c p (avoid p z))
  exact ⟨fun i => (kept (.left i) (fun p h touch => c.stackLeft p
    ⟨spill_inside c p touch, operand_inside (valid_layout c) (.left i) p h⟩)).trans (read_coefficients _ _ i),
    fun i => (kept (.right i) (fun p h touch => c.stackRight p
      ⟨spill_inside c p touch, operand_inside (valid_layout c) (.right i) p h⟩)).trans (read_coefficients _ _ i)⟩

private theorem copy_keeps (s : CPU) (r : Reg) (held : r = 3#5 ∨ r = 4#5) :
    (afterCopy s).reg r = s.reg r := by
  have copyKeeps (n : Nat) (q : CPU) : (runCopy q n).reg r = q.reg r := by
    induction n generalizing q with
    | zero => rfl
    | succ _ ih =>
      rw [runCopy]
      refine (run_keeps_register _ _ _ ?_).trans (ih q)
      rcases held with rfl | rfl <;> decide +kernel
  unfold afterCopy prepareCopy
  rw [copyKeeps]
  apply run_keeps_register
  rcases held with rfl | rfl <;> decide +kernel

private theorem platform_keeps (s : CPU) (r : Reg) (held : r = 3#5 ∨ r = 4#5) :
    (captured s).reg r = s.reg r ∧ (runDecoded leave s).reg r = s.reg r := by
  constructor <;> apply run_keeps_register <;> rcases held with rfl | rfl <;> decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10500000 in
theorem serial {base : Addr} (c : Invocation base) :
    ∃ out events, Path c.cpu c.cpu events out ∧ NativeResult c out ∧ Transcript c.cpu events := by
  have entry := enter_wrapper c
  have cap := capture_effect c.cpu
  have initialCtx : Context c.cpu c.cpu := ⟨fun _ h => h, c.modulus, c.inverse⟩
  have ctx := initialCtx.after_path c entry (fun p hp =>
    capture_outside c p (fun h => c.stackPool p ⟨spill_inside c p h, hp⟩))
  obtain ⟨left, right⟩ := inputs c
  have can : CanonicalMemory (layout c.cpu) (captured c.cpu).mem [] := by
    have canonical := c.canonicalLeft
    have canonical' := c.canonicalRight
    refine ⟨?_, ?_, fun _ missing => by cases missing⟩
    · intro i
      rw [left]
      exact canonical i
    · intro i
      rw [right]
      exact canonical' i
  obtain ⟨s, middle, body⟩ := run_stages c child_execution stages 62 _ [] (entry.keeps_placed c.placed)
    ctx cap.pointers cap.pc can aligned_sites initialized_plan fragments.2.1
  obtain ⟨copied, cm⟩ := copy_result c s body.pointers body.cursor body.placed body.context
  have committed : (afterCopy s).mem = commit (layout c.cpu) s.mem := cm.memory
  have copyFrame (p : Addr) (no : ¬ (fullRegion (layout c.cpu).result).Contains p) :
      (afterCopy s).mem.cells p = s.mem.cells p := by
    rw [committed]
    exact copied_outside _ _ _ 36 c.resultValid p no
  have ctxEnd := body.context.after_path c copied (fun p hp =>
    copyFrame p (fun out => c.resultPool p ⟨out, hp⟩))
  have returnPath := leave_wrapper c (copied.keeps_placed body.placed) ctxEnd cm.pc cm.sp
  have held (p : Addr) (inside : (spillRegion c.cpu).Contains p) :
      (afterCopy s).mem.cells p = (frameMemory c.cpu).cells p := by
    rw [copyFrame p (fun h => c.stackResult p ⟨spill_inside c p inside, h⟩)]
    rw [body.outside p (fun h => spill_child_apart c p ⟨inside, h⟩)
      (fun h => spill_work_apart c p ⟨inside, h⟩), cap.memory]
  have fin := return_effect c cm.sp held
  have entire := entry.append (body.path.append (copied.append returnPath))
  have semantic : Flow (layout c.cpu) plan (captured c.cpu).mem s.mem := by
    have stagesMap : stages.map Prod.fst = plan := by decide +kernel
    simpa only [stagesMap] using body.flow
  have value := flow_reference (valid_layout c) semantic _ _ c.canonicalLeft c.canonicalRight left right
  refine ⟨_, _, entire, ⟨?_, fin.returns, fin.stack, fin.saved, ?_, ?_⟩, ?_⟩
  · rw [fin.memory, committed]
    exact value
  · have kept (r : Reg) (heldReg : r = 3#5 ∨ r = 4#5) (bodyReg : s.reg r = (captured c.cpu).reg r) :
        (runDecoded leave (afterCopy s)).reg r = c.cpu.reg r :=
      (platform_keeps _ r heldReg).2.trans ((copy_keeps s r heldReg).trans
        (bodyReg.trans (platform_keeps c.cpu r heldReg).1))
    exact ⟨kept _ (.inl rfl) body.platform.1, kept _ (.inr rfl) body.platform.2⟩
  · intro p stackAway resultAway
    rw [fin.memory, copyFrame p resultAway,
      body.outside p (fun h => stackAway (child_inside c p h)) (fun h => stackAway (work_inside c p h))]
    exact capture_outside c p (fun h => stackAway (spill_inside c p h))
  · exact ⟨s, middle, body.trace, body.cursor, body.pointers, cm.pc, cm.sp, rfl⟩

end Crypto.BlsFp6Mul.RISCV64
