import Proofs.Ed25519Verify.X86Code
import Proofs.KzgChallenge.X86Setup

namespace Crypto.Ed25519.Verify.X86_64

open X86

def keyTest : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def acceptedJump : Instr := ⟨.jcc .e 10, 2⟩
def rejectStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 5), 5⟩
def rejectJump : Instr := ⟨.jmp (.rel 461), 5⟩

set_option maxRecDepth 12000 in
theorem key_gate_decodes :
    ((image.drop 14).take 4).mapM decode =
      some [keyTest, acceptedJump, rejectStatus, rejectJump] := by
  decide +kernel

def keyGate (s : Cpu) : Cpu :=
  let checked := step acceptedJump (step keyTest s)
  if s.regs.get .rax = 0#64 then checked else step rejectJump (step rejectStatus checked)

private theorem key_test (s : Cpu) (live : s.ms = none) :
    (step keyTest s).rip = s.rip + 3#64 ∧ (step keyTest s).regs = s.regs ∧
      (step keyTest s).mem = s.mem ∧ (step keyTest s).ms = none ∧
      (step keyTest s).flags.zf = decide (s.regs.get .rax = 0#64) := by
  simp [keyTest, X86.step, Cpu.stopped, live, Cpu.setRip, Cpu.setFlags, Cpu.readOperand,
    Cpu.getReg, wellFormed2, Operand.isMem, Flags.logic, Flags.fromResult, Value.isZero,
    Value.trunc_q, beq_eq_decide]

theorem key_gate (s : Cpu) (live : s.ms = none)
    (accepted : canonical (s.rip + 15#64) = true) (rejected : canonical (s.rip + 476#64) = true) :
    (keyGate s).rip = s.rip + (if s.regs.get .rax = 0#64 then 15 else 476) ∧
    (keyGate s).regs = (if s.regs.get .rax = 0#64 then s.regs else s.regs.set .rax 5) ∧
    (keyGate s).mem = s.mem ∧ (keyGate s).ms = none := by
  obtain ⟨pc, regs, mem, testLive, zf⟩ := key_test s live
  have target : (step keyTest s).rip + 2#64 + (10 : Val) = s.rip + 15#64 := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have branch := show step acceptedJump (step keyTest s) = _ from
    step_jcc (s := step keyTest s) (len := 2) .e 10 testLive (fun _ => by
      exact target.symm ▸ accepted)
  have good : Cc.e.eval (step keyTest s).flags = decide (s.regs.get .rax = 0#64) := zf
  by_cases key : s.regs.get .rax = 0#64
  · unfold keyGate
    rw [if_pos key, branch]
    have hwTarget : (step keyTest s).rip + 2#64 + 10#64 = s.rip + 15#64 := target
    simp [good, key, hwTarget, regs, mem, testLive]
  · have failed : step acceptedJump (step keyTest s) =
        {step keyTest s with rip := s.rip + 5#64} := by
      rw [branch]
      simp [good, key, pc, BitVec.add_assoc]
    let middle := step acceptedJump (step keyTest s)
    have shape : middle = _ := failed
    have running : middle.ms = none := by rw [shape]; exact testLive
    have status := show step rejectStatus middle = _ from
      Crypto.Kzg.Challenge.X86_64.move_imm_d middle .rax 5 5 running
    let endState := step rejectStatus middle
    have endLive : endState.ms = none := by rw [show endState = _ from status]; exact running
    have endPC : endState.rip = s.rip + 10#64 := by
      rw [show endState = _ from status, shape, BitVec.add_assoc]
      rfl
    have destination : endState.rip + 5#64 + (461 : Val) = s.rip + 476#64 := by
      rw [endPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have hwDestination : endState.rip + 5#64 + 461#64 = s.rip + 476#64 := destination
    have jump : step rejectJump endState = {endState with rip := s.rip + 476#64} := by
      simp [rejectJump, X86.step, Cpu.stopped, endLive, Cpu.setRipChecked,
        hwDestination, rejected]
    unfold keyGate
    rw [if_neg key, show step rejectJump (step rejectStatus (step acceptedJump (step keyTest s))) =
      _ from jump]
    simp [show endState = _ from status, shape, regs, mem, testLive, key]

end Crypto.Ed25519.Verify.X86_64
