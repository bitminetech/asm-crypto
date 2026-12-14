import Proofs.BlsFp12MulLineStandard.RISCVReturn
import Proofs.BlsFp12MulLineStandard.RISCVChild

namespace Crypto.BlsFp12MulLineStandard.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside frame_base_end)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot)
open Crypto.AES128CTR.RISCV64 (Op observations observations_length observations_append linear_run_pc runDecoded run_keeps_register)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul (reduced coefficients)

structure Public (s t : CPU) : Prop where
  input : s.reg 10#5 = t.reg 10#5
  line : s.reg 11#5 = t.reg 11#5
  output : s.reg 12#5 = t.reg 12#5
  stack : s.reg 2#5 = t.reg 2#5
  link : s.reg 1#5 = t.reg 1#5

theorem Public.layout {s t : CPU} (p : Public s t) : layout s = layout t := by
  unfold RISCV64.layout frame
  have inEq : s.reg (10 : Reg) = t.reg (10 : Reg) := p.input
  have lineEq : s.reg (11 : Reg) = t.reg (11 : Reg) := p.line
  have outEq : s.reg (12 : Reg) = t.reg (12 : Reg) := p.output
  have stackEq : s.reg (2 : Reg) = t.reg (2 : Reg) := p.stack
  rw [inEq, lineEq, outEq, stackEq]

private theorem spPublic {s t : CPU} (p : s.reg 2#5 = t.reg 2#5) :
    ∀ r ∈ ([2#5] : List Reg), s.reg r = t.reg r := by
  intro r member
  have eq : r = 2#5 := by simpa using member
  rw [eq, p]

private theorem enter_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations enter s = observations enter t := by
  have head := sized_phase_public windows.1 (by decide +kernel) pc
    (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
  have ready (x : CPU) : runDecoded allocation x = (x.advance 4).put 2 (layout x).workBase := reserve x
  have afterPC : (runDecoded allocation s).pc = (runDecoded allocation t).pc := by
    rw [ready, ready]
    exact congrArg (· + 4#64) pc
  have afterSP : (runDecoded allocation s).reg 2#5 = (runDecoded allocation t).reg 2#5 := by
    rw [ready, ready]
    simp only [Crypto.RISCV64.reg_put, if_neg (by decide : 2#5 ≠ 0), if_pos rfl]
    change s.reg 2#5 - 592#64 = t.reg 2#5 - 592#64
    rw [sp]
  have tail := sized_phase_public windows.2.1 (by decide +kernel) afterPC
    (by intro r h; change r ∈ ([2#5] : List Reg) at h; exact spPublic afterSP r h)
  rw [partitions.1, observations_append, observations_append, head, tail]

private theorem leave_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations leave s = observations leave t := by
  have front := sized_phase_public windows.2.2.1 (by decide +kernel) pc
    (by intro r h; change r ∈ ([2#5] : List Reg) at h; exact spPublic sp r h)
  have after : (runDecoded restores s).pc = (runDecoded restores t).pc := by
    rw [linear_run_pc _ _ (by decide +kernel), linear_run_pc _ _ (by decide +kernel), pc]
  have back := sized_phase_public windows.2.2.2 (by decide +kernel) after
    (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
  rw [partitions.2, observations_append, observations_append, front, back]

def inputValue (s : CPU) : Inputs := fun b => (readFp6 s.mem ((layout s).inputBase b)).bytes
def outputValue (s t : CPU) :=
  ((readFp6 t.mem (layout s).resultBase).values,
   (readFp6 t.mem ((layout s).resultBase + 288#64)).values)

set_option maxHeartbeats 4000000 in
theorem output_tuple (s t : CPU) :
    outputValue s t = ((read (layout s) t.mem (.work 5), read (layout s) t.mem (.work 6), read (layout s) t.mem (.work 7)),
      (read (layout s) t.mem (.work 8), read (layout s) t.mem (.work 9), read (layout s) t.mem (.work 10))) := by
  simp only [outputValue, readFp6, Crypto.BlsFp6Neg.Coefficients.values,
    Crypto.BlsFp6Neg.gatherFp6, Crypto.BlsFp6Neg.coefficientRegion,
    Crypto.BlsFp6Neg.coefficientOffset, BitVec.add_assoc]
  rfl

theorem read_agree {l : Layout} {s t : CPU} (valid : l.Valid) (a : Operand)
    (equal : ReadSame s.mem t.mem (a.region l)) :
    read l s.mem a = read l t.mem a := by
  let lower := equal.limbs (a.valid valid) (by change 48 ≤ 96; decide)
  let upper := Crypto.BlsFp12Conjugate.slice (a.region l) 48 48
  have high : ReadSame s.mem t.mem upper := fun p hit =>
    equal p (Crypto.BlsFp12Conjugate.slice_inside _ _ _ (a.valid valid)
      (by change 48 + 48 ≤ 96; decide) (by decide) p hit)
  have word : readLimbs s.mem (a.address l + 48#64) = readLimbs t.mem (a.address l + 48#64) :=
    high.limbs (Crypto.BlsFp12Conjugate.slice_valid _ _ _ (a.valid valid)
      (by change 48 + 48 ≤ 96; decide) (by decide)) (by change 48 ≤ 48; decide)
  exact Prod.ext (congrArg Crypto.BlsFpNeg.Words.value lower) (congrArg Crypto.BlsFpNeg.Words.value word)

private theorem input_agrees {base : Addr} (c : Invocation base) (i : Fin 3 × Fin 3) :
    read (layout c.cpu) (prologueState c.cpu).mem (.input i) = read (layout c.cpu) c.cpu.mem (.input i) := by
  apply read_agree (valid_layout c)
  intro p hit
  apply prologue_outside c p
  exact fun frame => c.inputStack i.1 p ⟨Operand.inside (valid_layout c) (.input i) hit,
    saved_region_inside c p frame⟩

private theorem initial_values {base : Addr} (c : Invocation base) (i : Fin 3 × Fin 3) :
    read (layout c.cpu) (prologueState c.cpu).mem (.input i) =
      inputs (inputValue c.cpu) i := by
  rw [input_agrees]
  rcases i with ⟨b, i⟩
  fin_cases i <;>
    simp [inputs, inputValue, readFp6, read, Crypto.BlsFp6Neg.gatherFp6, Crypto.BlsFp6Neg.readFp2,
      coefficients, Crypto.BlsFp6MulV.representative, Crypto.BlsFp6Neg.Coefficients.bytes,
      Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words,
      Operand.address, Operand.offset, Operand.group, Layout.group,
      Crypto.BlsFp6Neg.coefficientRegion, Crypto.BlsFp6Neg.coefficientOffset] <;> exact ⟨rfl, rfl⟩

private theorem input_reduced {base : Addr} (c : Invocation base) :
    canonicalInputs (inputValue c.cpu) := by
  intro b i
  have h := c.inputReduced (b, i)
  have eq := initial_values c (b, i)
  change reduced (inputs (inputValue c.cpu) (b, i))
  exact eq ▸ ((input_agrees c (b, i)).symm ▸ h)

private theorem stage_start {base : Addr} (c : Invocation base) :
    Cursor c (prologueState c.cpu) 56 ∧
      ReducedMemory (read (layout c.cpu)) (prologueState c.cpu).mem [] := by
  have cap := entry_effect c.cpu
  exact ⟨⟨cap.2, cap.1, (Context.initial c).advance (enter_path c)⟩,
    ⟨fun i => (input_agrees c i).symm ▸ c.inputReduced i, fun _ h => by cases h⟩⟩

structure SerialResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : outputValue c.cpu out = reference (inputValue c.cpu)
  status : out.reg 10#5 = 0#64
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  link : out.reg 1#5 = c.cpu.reg 1#5
  regs : Kept c.cpu out
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem exit_serial {base : Addr} (c : Invocation base) {out : CPU} {events}
    (body : StagesResult c (prologueState c.cpu) out stages events) :
    SerialResult c (runDecoded leave out) := by
  have done := return_effect c body.cursor.pointers.work (fun p inFrame =>
    (body.outside p (saved_region_no_child c p inFrame) (saved_region_no_work c p inFrame)
      (fun h => c.outputStack p ⟨h, saved_region_inside c p inFrame⟩)).trans
        (congrArg (fun m : Arm64.Memory => m.cells p) (prologue_memory c.cpu)))
  have value := Flow.reference
    (show Flow (read (layout c.cpu)) plan (prologueState c.cpu).mem out.mem from body.flow)
    (inputValue c.cpu) (input_reduced c) (initial_values c)
  have preserved : ∀ r : Reg, r = 3 ∨ r = 4 ∨ r = 8 →
      (prologueState c.cpu).reg r = c.cpu.reg r := by
    intro r hit
    change (runDecoded enter c.cpu).reg r = c.cpu.reg r
    apply run_keeps_register
    rcases hit with rfl | rfl | rfl <;> decide +kernel
  refine ⟨?_, done.status, done.pc, done.stack, done.saved (frameSlot 0) (by decide +kernel), ?_, ?_⟩
  · rw [output_tuple, done.memory]
    exact value
  · intro r held
    have locate : ∀ r : Reg, r ∈ AbiRegs →
        (r = 3 ∨ r = 4 ∨ r = 8) ∨ ∃ f : Fin savedSlots.length, (savedSlots.get f).register = r := by decide +kernel
    rcases locate r held with special | ⟨f, named⟩
    · have isReg : ∀ r : Reg, r = 3 ∨ r = 4 ∨ r = 8 → r ≠ 2 ∧ r ≠ 10 ∧
          ∀ slot ∈ savedSlots, slot.register ≠ r := by decide +kernel
      obtain ⟨stack, status, unchanged⟩ := isReg r special
      exact (done.kept r stack status unchanged).trans ((body.keeps r held).trans (preserved r special))
    · rw [← named]
      exact done.saved _ (List.get_mem _ _)
  · intro p noStack noOutput
    rw [done.memory]
    exact (body.outside p (fun hit => noStack (child_inside c p hit))
      (fun hit => noStack (work_inside c p hit)) noOutput).trans
      (prologue_outside c p (fun hit => noStack (saved_region_inside c p hit)))

def instructionBound : Nat := enter.length + stageBudget childBound stages + leave.length

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem paired {base : Addr} (c d : Invocation base) (same : Public c.cpu d.cpu) :
    ∃ outL outR trace, trace.length ≤ instructionBound ∧
      Native c c.cpu trace outL ∧ Native d d.cpu trace outR ∧
      SerialResult c outL ∧ SerialResult d outR := by
  have left := stage_start c
  have right := stage_start d
  have startsMatch := enter_public (c.pc.trans d.pc.symm) same.stack
  have init : initialized [] (stages.map Prod.fst) = true := by decide +kernel
  obtain ⟨s, t, events, bound, bodyL, bodyR⟩ := stages_pair childBound child_pair c d same.layout
    stages 56 [] left.1 right.1 left.2 right.2 (fun _ h => h) fragments.2.1 init confirmed_plan
  have endsMatch := leave_public
    (bodyL.cursor.pc.trans ((congrArg (· + 494#64) (c.pc.trans d.pc.symm)).trans bodyR.cursor.pc.symm))
    (bodyL.cursor.pointers.work.trans ((congrArg Layout.workBase same.layout).trans bodyR.cursor.pointers.work.symm))
  have startL : Native c c.cpu (observations enter c.cpu) (prologueState c.cpu) :=
    .segment (i := .wrapper) (.initial c) (enter_path c)
  have startR : Native d d.cpu (observations enter d.cpu) (prologueState d.cpu) :=
    .segment (i := .wrapper) (.initial d) (enter_path d)
  have stopL : Native c s (observations leave s) (runDecoded leave s) :=
    .segment (i := .wrapper) bodyL.cursor.ctx
      (leave_path c bodyL.cursor.ctx bodyL.cursor.pc bodyL.cursor.pointers.work)
  have stopR : Native d t (observations leave t) (runDecoded leave t) :=
    .segment (i := .wrapper) bodyR.cursor.ctx
      (leave_path d bodyR.cursor.ctx bodyR.cursor.pc bodyR.cursor.pointers.work)
  refine ⟨_, _, observations enter c.cpu ++ (events ++ observations leave s), ?_,
    .append startL (.append bodyL.path stopL), ?_, exit_serial c bodyL, exit_serial d bodyR⟩
  · simp only [List.length_append, observations_length, instructionBound]
    omega
  · rw [startsMatch, endsMatch]
    exact .append startR (.append bodyR.path stopR)

end Crypto.BlsFp12MulLineStandard.RISCV64
