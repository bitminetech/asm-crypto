import Proofs.ChaCha20.X86BlockTrace
import Proofs.ChaCha20.X86LinkedExecution

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.X86_64 (Event AccessForm)
open Crypto.HMACSHA256.X86_64 (q_trunc)

def copyEvents (w : CopyWidth) (s : Cpu) : List Event :=
  [(s.rip, w.load, [⟨false, source s, w.bytes⟩]),
    (atByte s.rip w.load.len, w.mix, [⟨false, scratch s, w.bytes⟩]),
    (atByte s.rip (w.load.len + w.mix.len), w.save, [⟨true, target s, w.bytes⟩])]

theorem observations_append (a b : List Instr) (s : Cpu) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i a ih => simp only [List.cons_append, observations, execute, List.foldl_cons, ih]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem copy_events (w : CopyWidth) (s : Cpu) (live : s.stopped = false) :
    observations w.copy s = copyEvents w s := by
  have firstLive : (loadedSlice w s).stopped = false := live
  have forms :
      accessForms w.load = some [⟨false, {base := some .r13, index := some .rcx}, w.bytes⟩] ∧
      accessForms w.mix = some [⟨false, {base := some .rsp, index := some .rcx}, w.bytes⟩] ∧
      accessForms w.save = some [⟨true, {base := some .r14, index := some .rcx}, w.bytes⟩] := by
    cases w <;> exact ⟨rfl, rfl, rfl⟩
  simp only [CopyWidth.copy, observations, load_slice w s live, mix_slice w _ firstLive, copyEvents,
    accessed, forms.1, forms.2.1, forms.2.2, Option.map_some, List.map_cons, List.map_nil, Option.getD_some]
  cases w <;> simp (config := {decide := true}) [loadedSlice, mixedSlice, source, target, scratch, atByte,
    Cpu.undefBit, Regs.get_set_ne, BitVec.add_assoc, AccessForm.eval, Ea.addr, Ea.offset, Scale.toVal,
    CopyWidth.load, CopyWidth.mix]

structure SameCopyCursor (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  input : s.regs.get .r13 = t.regs.get .r13
  output : s.regs.get .r14 = t.regs.get .r14
  count : s.regs.get .r15 = t.regs.get .r15
  index : copyIndex s = copyIndex t

theorem SameCopyCursor.events {s t : Cpu} (same : SameCopyCursor s t) (w : CopyWidth) :
    copyEvents w s = copyEvents w t := by
  rw [copyEvents, copyEvents, same.pc]
  have idx : s.regs.get .rcx = t.regs.get .rcx := same.index
  simp only [scratch, source, target, same.stack, same.input, same.output, idx]

def controlEvents (w : CopyWidth) (pc : Val) : List Event :=
  match w.control with
  | [advance, cmp, branch] =>
    [(pc, advance, []), (atByte pc advance.len, cmp, []), (atByte pc (advance.len + cmp.len), branch, [])]
  | _ => []

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem control_events (w : CopyWidth) (s : Cpu) (live : s.stopped = false) :
    observations w.control s = controlEvents w s.rip := by
  have status : s.ms = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp live)
  cases w <;>
    simp (config := {decide := true}) only [CopyWidth.control, observations, controlEvents, accessed,
      accessForms, Crypto.X86_64.accessForms, Option.map_some, List.map_nil, Option.getD_some,
      step, live, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.stopped, Cpu.readOperand, Cpu.writeOperand,
      Instr.op, Instr.len, Op.lockIllegal, wellFormed2, Operand.isMem, atByte,
      BitVec.add_assoc, reduceCtorEq, Bool.false_eq_true, if_false, Option.isSome_none,
      status, Crypto.X86_64.form, List.nil_append, List.map_nil]
  all_goals rfl

private theorem SameCopyCursor.keep {s t a b : Cpu} (same : SameCopyCursor s t)
    (first : ∀ r : GPR, r ≠ .rax → a.regs.get r = s.regs.get r)
    (last : ∀ r : GPR, r ≠ .rax → b.regs.get r = t.regs.get r)
    (pc : a.rip = b.rip) : SameCopyCursor a b := by
  have eq (r : GPR) (other : r ≠ .rax) (h : s.regs.get r = t.regs.get r) :
      a.regs.get r = b.regs.get r := (first r other).trans (h.trans (last r other).symm)
  exact ⟨pc, eq _ (by decide) same.stack, eq _ (by decide) same.input, eq _ (by decide) same.output,
    eq _ (by decide) same.count, eq _ (by decide) same.index⟩

private theorem SameCopyCursor.limit {s t : Cpu} (same : SameCopyCursor s t) (w : CopyWidth) :
    w.limit s = w.limit t := by
  cases w
  · rfl
  · exact same.count

def copyNext (w : CopyWidth) (x : Cpu) : Cpu := execute w.control (execute w.copy x)

structure CopyAdvance (w : CopyWidth) (n : Nat) (s : Cpu) : Prop where
  source : source (copyNext w s) = atByte (source s) w.bytes
  target : target (copyNext w s) = atByte (target s) w.bytes
  scratch : scratch (copyNext w s) = atByte (scratch s) w.bytes
  entry : n ≠ 0 → CopyEntry w n (copyNext w s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4400000 in
theorem copy_advance (w : CopyWidth) (n : Nat) (x : Cpu) (entry : CopyEntry w (n + 1) x) :
    CopyAdvance w n x := by
  let copied := execute w.copy x
  let y := execute w.control copied
  have copy := copy_step w x entry.live
  have control : CopyControl w copied y := copy_control w copied copy.2.2.1 (by
    rw [copy.2.1, BitVec.add_sub_cancel]; exact entry.pc)
  have keep (r : GPR) (hr : r ≠ .rcx) (ha : r ≠ .rax) :=
    (control.preserved r hr).trans (copy.2.2.2 r ha)
  have offset : copyIndex y = copyIndex x + BitVec.ofNat 64 w.bytes := by
    rw [control.index]
    exact congrArg (· + BitVec.ofNat 64 w.bytes) (copy.2.2.2 .rcx (by decide))
  have fits := (w.limit x).isLt
  have count := entry.limit
  rw [Nat.mul_succ] at count
  have indexNat : (copyIndex y).toNat = (copyIndex x).toNat + w.bytes := by
    have width : w.bytes < 2 ^ 64 := by cases w <;> decide
    rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width, Nat.mod_eq_of_lt (by omega)]
  have limitCopy : w.limit copied = w.limit x := by
    cases w
    · rfl
    · exact copy.2.2.2 .r15 (by decide)
  have limitNext : w.limit y = w.limit x := by
    cases w
    · rfl
    · exact keep .r15 (by decide) (by decide)
  have moved : source y = atByte (source x) w.bytes ∧ target y = atByte (target x) w.bytes ∧
      scratch y = atByte (scratch x) w.bytes := by
    change y.regs.get .rcx = _ at offset
    simp only [source, target, scratch, atByte, offset, copyIndex,
      keep .r13 (by decide) (by decide), keep .r14 (by decide) (by decide),
      keep .rsp (by decide) (by decide), BitVec.add_assoc, true_and]
  refine ⟨moved.1, moved.2.1, moved.2.2, ?_⟩
  intro continues
  change CopyEntry w n y
  have more : (copyIndex y).toNat < (w.limit copied).toNat := by
    have positive : 0 < w.bytes := by cases w <;> decide
    have product := Nat.mul_pos positive (Nat.pos_of_ne_zero continues)
    rw [indexNat, limitCopy]
    omega
  refine ⟨control.live, ?_, ?_, ?_, ?_⟩
  · rw [control.pc, if_pos more, copy.2.1, BitVec.add_sub_cancel]
    exact entry.pc
  · rw [limitNext, indexNat, entry.limit, Nat.mul_succ]
    omega
  · intro i hi j hj
    rw [moved.1, moved.2.1, atByte_add, atByte_add]
    apply entry.sourceSeparate <;> rw [Nat.mul_succ] <;> omega
  · intro i hi j hj
    rw [moved.2.2, moved.2.1, atByte_add, atByte_add]
    apply entry.scratchSeparate <;> rw [Nat.mul_succ] <;> omega

attribute [local irreducible] execute runCopy in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5800000 in
theorem copy_public_trace (w : CopyWidth) (n : Nat) (s t : Cpu) (same : SameCopyCursor s t)
    (a : CopyEntry w n s) (b : CopyEntry w n t) :
    observations (copyPath w n) s = observations (copyPath w n) t ∧
      SameCopyCursor (runCopy w n s) (runCopy w n t) := by
  induction n generalizing s t with
  | zero => rw [runCopy, runCopy]; exact ⟨rfl, same⟩
  | succ n ih =>
    let aCopy := execute w.copy s
    let bCopy := execute w.copy t
    let aNext := execute w.control aCopy
    let bNext := execute w.control bCopy
    have ea := copy_step w s a.live
    have eb := copy_step w t b.live
    have ca : CopyControl w aCopy aNext := copy_control w aCopy ea.2.2.1 (by
      rw [ea.2.1, BitVec.add_sub_cancel]; exact a.pc)
    have cb : CopyControl w bCopy bNext := copy_control w bCopy eb.2.2.1 (by
      rw [eb.2.1, BitVec.add_sub_cancel]; exact b.pc)
    have middle : SameCopyCursor aCopy bCopy :=
      same.keep ea.2.2.2 eb.2.2.2 (by rw [ea.2.1, eb.2.1, same.pc])
    have index : copyIndex aNext = copyIndex bNext := by rw [ca.index, cb.index, middle.index]
    have next : SameCopyCursor aNext bNext := by
      refine ⟨?_, ?_, ?_, ?_, ?_, index⟩
      · rw [ca.pc, cb.pc, index, middle.limit w, middle.pc]
      · rw [ca.preserved .rsp (by decide), cb.preserved .rsp (by decide), middle.stack]
      · rw [ca.preserved .r13 (by decide), cb.preserved .r13 (by decide), middle.input]
      · rw [ca.preserved .r14 (by decide), cb.preserved .r14 (by decide), middle.output]
      · rw [ca.preserved .r15 (by decide), cb.preserved .r15 (by decide), middle.count]
    have cycle : observations w.cycle s = observations w.cycle t := by
      rw [CopyWidth.cycle, observations_append, observations_append, copy_events w s a.live,
        copy_events w t b.live, same.events w, control_events w aCopy ea.2.2.1,
        control_events w bCopy eb.2.2.1, middle.pc]
    rw [copyPath, observations_append, observations_append, cycle, runCopy, runCopy]
    rw [CopyWidth.cycle]
    have runCycle (x : Cpu) : execute (w.copy ++ w.control) x = execute w.control (execute w.copy x) :=
      by simp only [execute, List.foldl_append]
    rw [runCycle, runCycle]
    cases n with
    | zero => rw [runCopy, runCopy]; exact ⟨rfl, next⟩
    | succ n =>
      obtain ⟨events, cursor⟩ := ih aNext bNext next
        ((copy_advance w (n + 1) s a).entry (Nat.succ_ne_zero _))
        ((copy_advance w (n + 1) t b).entry (Nat.succ_ne_zero _))
      rw [events]
      exact ⟨rfl, cursor⟩

end Crypto.ChaCha20.X86_64
