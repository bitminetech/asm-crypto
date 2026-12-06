import Proofs.KzgBlobToPoly.X86Iteration

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)

def checkedStatus (s : Cpu) := execute testStatus s

def clearedStatus (s : Cpu) := step success s

def successfulTailTrace (s : Cpu) : List Event :=
  wrapperEvents testIndex s ++ wrapperEvents [success] (tested s)

def failingTailTrace (s : Cpu) : List Event := wrapperEvents testStatus s

def resumeTrace (s : Cpu) : List Event :=
  failingTailTrace s ++ wrapperEvents increment (checkedStatus s)

def nextState (s : Cpu) := advanced (checkedStatus s)

structure ExitPoint {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = base + 66#64
  live : s.ms = none
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 56#64

private theorem clear_effect (s : Cpu) (live : s.ms = none) :
    clearedStatus s = {s with regs := s.regs.set .rax 0#64, rip := s.rip + 5#64} := by
  simp [clearedStatus, success, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip,
    Cpu.readOperand, Cpu.writeOperand, wellFormed2, Operand.isMem, Value.trunc, Value.writeView, Size.mask]

theorem status_effect {s : Cpu} (live : s.ms = none)
    (target : canonical (s.rip + 16#64) = true) :
    (checkedStatus s).rip = s.rip + (if s.regs.get .rax = 0 then 5#64 else 16#64) ∧
      (checkedStatus s).regs = s.regs ∧ (checkedStatus s).mem = s.mem ∧ (checkedStatus s).ms = none := by
  let op : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  have tested : step op s = (s.undefBit.2.setFlags
      (Flags.logic .q (s.regs.get .rax) s.undefBit.1 s.flags)).setRip (s.rip + 3#64) := by
    simp [op, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg]
  let t := step op s
  have active : t.ms = none := by
    change (step op s).ms = _
    rw [tested]
    exact live
  have taken : t.rip + 2#64 + 11#64 = s.rip + 16#64 := by
    change (step op s).rip + 2#64 + 11#64 = _
    rw [tested]
    change s.rip + 3#64 + 2#64 + 11#64 = _
    simp only [BitVec.add_assoc]
    rfl
  have zf : Cc.ne.eval t.flags = !(decide (s.regs.get .rax = 0)) := by
    change Cc.ne.eval (step op s).flags = _
    rw [tested]
    simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q, beq_eq_decide]
  change (step ⟨.jcc .ne 11#64, 2⟩ t).rip = _ ∧
    (step ⟨.jcc .ne 11#64, 2⟩ t).regs = _ ∧
    (step ⟨.jcc .ne 11#64, 2⟩ t).mem = _ ∧
    (step ⟨.jcc .ne 11#64, 2⟩ t).ms = _
  rw [step_jcc _ _ active (fun _ => taken.symm ▸ target), zf, taken]
  by_cases zero : s.regs.get .rax = 0#64
  all_goals simp [zero, t, tested, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, live, BitVec.add_assoc]

theorem exit_on_success {base : Val} {c : Invocation base} {s : Cpu}
    (point : Cursor c s c.n) (res : ParserResources c s) :
    LinkedReplay (family base) c.authority s (successfulTailTrace s) (clearedStatus (tested s)) ∧
      ExitPoint c (clearedStatus (tested s)) ∧
      (clearedStatus (tested s)).regs.get .rax = 0 ∧ (clearedStatus (tested s)).mem = s.mem := by
  have target : canonical (base + 61#64) = true := canonical_site c .wrapper 61 (by decide +kernel)
  have branchAddress : s.rip + 35#64 = base + 61#64 := by rw [point.pc, BitVec.add_assoc]; rfl
  have body := test_effect s point.live (branchAddress.symm ▸ target)
  have pc : (tested s).rip = base + 61#64 := by
    rw [test_pc point.pc point.live point.index point.count (Nat.le_refl _) c.count_fits target, if_neg (Nat.lt_irrefl _)]
  have head := wrapper_fragment (ops := testIndex) (by decide +kernel) (res.loaded .wrapper)
    (c.code .wrapper) point.pc body.2.2.2 ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have effect := clear_effect (tested s) body.2.2.2
  have stop : (clearedStatus (tested s)).ms = none := by rw [effect]; exact body.2.2.2
  have tail := wrapper_fragment (ops := [success]) (by decide +kernel)
    (head.keeps_code (c.code .wrapper) (res.loaded .wrapper)) (c.code .wrapper) pc stop ⟨⟨[], rfl, by simp⟩, trivial⟩
  refine ⟨head.append tail, ⟨?_, stop, ?_⟩, ?_, ?_⟩
  · rw [effect]
    change (tested s).rip + 5#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  · rw [effect]
    change (((tested s).regs).set .rax _).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : .rax ≠ .rsp), body.2.1, point.stack]
  · rw [effect]
    change ((tested s).regs.set .rax 0#64).get .rax = 0#64
    exact Regs.get_set_same _ _ _
  · rw [effect]
    exact body.2.2.1

theorem exit_on_reject {base : Val} {c : Invocation base} {before s : Cpu} {i : Nat}
    {events : List Event} (point : Cursor c before i)
    (step : Iteration c before s i events) (res : ParserResources c s)
    (failure : s.regs.get .rax = 10) :
    LinkedReplay (family base) c.authority s (failingTailTrace s) (checkedStatus s) ∧
      ExitPoint c (checkedStatus s) ∧
      (checkedStatus s).regs.get .rax = 10 ∧ (checkedStatus s).mem = s.mem := by
  have site : s.rip + 16#64 = base + 66#64 := by rw [step.returned, BitVec.add_assoc]; rfl
  have target : canonical (base + 66#64) = true := canonical_site c .wrapper 66 (by decide +kernel)
  have effect := status_effect step.live (site.symm ▸ target)
  have tail := wrapper_fragment (ops := testStatus) (by decide +kernel) (res.loaded .wrapper)
    (c.code .wrapper) step.returned effect.2.2.2 ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  refine ⟨tail, ⟨?_, effect.2.2.2, ?_⟩, ?_, effect.2.2.1⟩
  · rw [effect.1, failure, if_neg (by decide : (10 : Val) ≠ 0)]
    exact site
  · rw [effect.2.1, step.stack, point.stack]
  · rw [effect.2.1, failure]

theorem resume {base : Val} {c : Invocation base} {before s : Cpu} {i : Nat}
    {events : List Event} (point : Cursor c before i)
    (step : Iteration c before s i events) (res : ParserResources c s)
    (ok : s.regs.get .rax = 0) :
    LinkedReplay (family base) c.authority s (resumeTrace s) (nextState s) ∧
      Cursor c (nextState s) (i + 1) ∧ (nextState s).mem = s.mem := by
  have site : s.rip + 16#64 = base + 66#64 := by rw [step.returned, BitVec.add_assoc]; rfl
  have target : canonical (base + 66#64) = true := canonical_site c .wrapper 66 (by decide +kernel)
  have effect := status_effect step.live (site.symm ▸ target)
  have pre := wrapper_fragment (ops := testStatus) (by decide +kernel) (res.loaded .wrapper)
    (c.code .wrapper) step.returned effect.2.2.2 ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have pc : (checkedStatus s).rip = base + 55#64 := by
    rw [effect.1, ok, if_pos rfl, step.returned, BitVec.add_assoc]; rfl
  have wraps : canonical (base + 26#64) = true := canonical_site c .wrapper 26 (by decide +kernel)
  have advance := advance_effect pc effect.2.2.2 wraps
  have tail := wrapper_fragment (ops := increment) (by decide +kernel)
    (pre.keeps_code (c.code .wrapper) (res.loaded .wrapper)) (c.code .wrapper) pc advance.2.2.2
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have stable (r : GPR) (other : .r13 ≠ r) : (nextState s).regs.get r = s.regs.get r := by
    unfold nextState
    rw [advance.2.1, Regs.get_set_ne _ _ _ _ other, effect.2.1]
  refine ⟨pre.append tail, ⟨advance.1, advance.2.2.2, (stable _ (by decide)).trans (step.stack.trans point.stack),
    (stable _ (by decide)).trans ((step.saved 0).trans point.output),
    (stable _ (by decide)).trans ((step.saved 1).trans point.input),
    (stable _ (by decide)).trans ((step.saved 2).trans point.count), ?_⟩,
    advance.2.2.1.trans effect.2.2.1⟩
  unfold nextState
  rw [advance.2.1, Regs.get_set_same, effect.2.1]
  have idx : s.regs.get .r13 = before.regs.get .r13 := step.saved 3
  rw [idx, point.index, BitVec.ofNat_add]

end Crypto.Kzg.BlobToPoly.X86_64
