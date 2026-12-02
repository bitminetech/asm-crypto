import Proofs.AES128CTR.X86CtrXorControl

namespace Crypto.AES128CTR.X86_64

set_option maxRecDepth 8192

open X86
open Crypto.Reference (CTRIncrement)
open Crypto.ChaCha20.X86_64 (execute)

def ctrIncrement (s : Cpu) (mode : CTRIncrement) : Cpu :=
  let selected := execute ctrIncrementGate s
  let stepped := execute (incrementCode mode) selected
  if mode = .full then step ctrFullJump stepped else stepped

private theorem ctr_increment_full (s : Cpu) : ctrIncrement s .full =
    step ctrFullJump (execute (incrementCode .full) (execute ctrIncrementGate s)) := rfl

private theorem ctr_increment_low (s : Cpu) : ctrIncrement s .low32 =
    execute (incrementCode .low32) (execute ctrIncrementGate s) := rfl

private theorem stage_latch_split (s : Cpu) :
    execute ctrStageLatch s = step ⟨.jcc .b (-64#64), 2⟩ (execute (ctrStageLatch.take 2) s) := rfl

private theorem stage_latch_head (s : Cpu) : execute (ctrStageLatch.take 2) s =
    step ⟨.bin .cmp .d (.reg .rcx) (.imm 64#64), 3⟩ (step ⟨.bin .add .d (.reg .rcx) (.imm 16#64), 3⟩ s) := rfl

attribute [local irreducible] execute ctrIncrement

set_option maxHeartbeats 650000 in
theorem ctr_increment_effect (base : Val) (s : Cpu) (mode : CTRIncrement) (live : s.ms = none)
    (pc : s.rip = ctrXorPC base 0x4c) (value : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (low : canonical (ctrXorPC base 0x5e) = true) (finish : canonical (ctrXorPC base 0x6f) = true) :
    let out := ctrIncrement s mode
    counterRegisters out = (counterRegisters s).advance mode ∧
    (∀ r, r ≠ .r14 → r ≠ .r15 → r ≠ .rdx → out.regs.get r = s.regs.get r) ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = ctrXorPC base 0x6f := by
  let selected := execute ctrIncrementGate s
  obtain ⟨regs, mem, active, cursor⟩ := ctr_increment_gate_effect base s mode live pc value low
  have input : counterRegisters selected = counterRegisters s := by
    unfold counterRegisters
    rw [regs]
  cases mode
  · let stepped := execute (incrementCode .full) selected
    obtain ⟨counter, memory, running, pos, gprs⟩ := increment_full_effect selected active
    have atJump : stepped.rip = ctrXorPC base 0x5c := by
      rw [pos, cursor]
      exact ctr_pc_plus base 0x54 8
    have jump := ctr_full_jump_effect base stepped running atJump finish
    dsimp only
    rw [ctr_increment_full s, show step ctrFullJump (execute (incrementCode .full) selected) = _ from jump]
    refine ⟨counter.trans (congrArg (·.advance .full) input), ?_, memory.trans mem, running, rfl⟩
    intro r hi lo val
    exact (gprs r hi lo val).trans (congrArg (fun rs : Regs => rs.get r) regs)
  · obtain ⟨counter, memory, running, pos, gprs⟩ := increment_low32_effect selected active
    simp only [ctr_increment_low]
    refine ⟨counter.trans (congrArg (·.advance .low32) input), ?_, memory.trans mem, running, ?_⟩
    · intro r hi lo val
      exact (gprs r hi lo val).trans (congrArg (fun rs : Regs => rs.get r) regs)
    · change (execute (incrementCode .low32) selected).rip = _
      rw [pos, cursor]
      exact ctr_pc_plus base 0x5e 17

private theorem stage_counter_math (n : Fin 4) :
    let first := BitVec.ofNat 64 (16 * n.val)
    let next := BitVec.ofNat 64 (16 * (n.val + 1))
    Value.trunc .d first = first ∧ Flags.addResult .d first 16#64 = next ∧
      Value.trunc .d next = next ∧ Flags.subCF .d next 64#64 = decide (n.val + 1 < 4) := by
  fin_cases n <;> decide +kernel

theorem ctr_stage_latch_effect (base : Val) (s : Cpu) (n : Fin 4) (live : s.ms = none)
    (pc : s.rip = ctrXorPC base 0x6f) (count : s.regs.get .rcx = BitVec.ofNat 64 (16 * n.val))
    (loop : canonical (ctrXorPC base 0x37) = true) :
    let out := execute ctrStageLatch s
    out.regs = s.regs.set .rcx (BitVec.ofNat 64 (16 * (n.val + 1))) ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = ctrXorPC base (if n.val + 1 < 4 then 0x37 else 0x77) := by
  let first := BitVec.ofNat 64 (16 * n.val)
  let next := BitVec.ofNat 64 (16 * (n.val + 1))
  let test : Cpu := {s with
    regs := s.regs.set .rcx next
    flags := Flags.sub .d next 64#64 (Flags.add .d first 16#64 s.flags)
    rip := s.rip + 6#64}
  obtain ⟨width, added, nextWidth, branch⟩ := stage_counter_math n
  have add : step ⟨.bin .add .d (.reg .rcx) (.imm 16#64), 3⟩ s = {s with
      regs := s.regs.set .rcx next
      flags := Flags.add .d first 16#64 s.flags
      rip := s.rip + 3#64} := by
    simp only [X86.step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false]
    change (s.setReg .d .rcx (Flags.addResult .d (s.getReg .d .rcx) 16#64) |>.setFlags
      (Flags.add .d (s.getReg .d .rcx) 16#64 s.flags) |>.setRip (s.rip + 3#64)) = _
    simp only [Cpu.getReg, count, width, added, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView,
      nextWidth, first, next, Bool.false_eq_true, if_false, live]
  have formula : execute (ctrStageLatch.take 2) s = test := by
    rw [stage_latch_head, add, step_cmp_reg_imm _ _ _ (by exact live)]
    simp [Cpu.getReg, next, nextWidth, test, BitVec.add_assoc, show Value.trunc .d 64#64 = 64#64 from rfl]
  have jump : test.rip + 2#64 + (-64#64) = ctrXorPC base 0x37 := by
    change s.rip + 6#64 + 2#64 + (-64#64) = _
    rw [pc, ctrXorPC, ctrXorPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have done : test.rip + 2#64 = ctrXorPC base 0x77 := by
    change s.rip + 6#64 + 2#64 = _
    rw [pc, BitVec.add_assoc]
    exact ctr_pc_plus base 0x6f 8
  dsimp only
  rw [stage_latch_split, formula, step_jcc _ _ (show test.ms = none from live) (fun _ => by rwa [jump]),
    show Cc.b.eval test.flags = decide (n.val + 1 < 4) from branch]
  by_cases more : n.val + 1 < 4
  · simp only [more, decide_true, if_true]
    exact ⟨rfl, rfl, live, jump⟩
  · simp [more, done, test, next, live]

end Crypto.AES128CTR.X86_64
