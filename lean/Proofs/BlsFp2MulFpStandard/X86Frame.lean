import Proofs.BlsFp2MulFpStandard.X86Code

namespace Crypto.BlsFp2MulFpStandard.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveRegister run_save_registers restoreSlot pop_step)
open Crypto.BlsFp2Add.X86_64 (remembered keepPointers remember_effect args withArguments args_effect)

def spills : List (GPR × Nat) := [(.rbx, 1), (.rbp, 1), (.r12, 2)]
def reloads : List (GPR × Nat) := [(.r12, 2), (.rbp, 1), (.rbx, 1)]

def entered (s : Cpu) := remembered (spills.foldl saveRegister s)
def beforeReturn (s : Cpu) := reloads.foldl restoreSlot s

def returned (s : Cpu) : Cpu :=
  let t := beforeReturn s
  {t with regs := t.regs.set .rsp (t.regs.get .rsp + 8#64),
          rip := t.mem.readSize .q (t.regs.get .rsp)}

theorem enter_effect (s : Cpu) (live : s.ms = none) : execute enter s = entered s := by
  change (X86.run ((spills.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) ++ keepPointers) s) = _
  have split (x y : List Instr) (t : Cpu) : X86.run (x ++ y) t = X86.run y (X86.run x t) := by
    simp only [X86.run, List.foldl_append]
  rw [split, run_save_registers _ _ live]
  exact remember_effect _ live

theorem enter_stack (s : Cpu) : (entered s).regs.get .rsp = s.regs.get .rsp - 24#64 := by
  simp (config := {decide := true}) [entered, spills, saveRegister, remembered, Regs.get_set_ne, Regs.get_set_same,
    BitVec.sub_sub]

theorem leave_stack (s : Cpu) : (returned s).regs.get .rsp = s.regs.get .rsp + 32#64 := by
  simp (config := {decide := true}) [returned, beforeReturn, reloads, restoreSlot, Regs.get_set_ne,
    Regs.get_set_same, BitVec.add_assoc]

set_option maxHeartbeats 4000000 in
theorem leave_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 24#64)) = true) :
    execute leave s = returned s := by
  have readyStack : (beforeReturn s).regs.get .rsp = s.regs.get .rsp + 24#64 := by
    simp (config := {decide := true}) [beforeReturn, reloads, restoreSlot, Regs.get_set_ne,
      Regs.get_set_same, BitVec.add_assoc]
  have inMem : (beforeReturn s).mem = s.mem := by
    simp only [beforeReturn, reloads, List.foldl_cons, List.foldl_nil, restoreSlot]
  have readyLive : (beforeReturn s).ms = none := live
  have readyTarget : canonical ((beforeReturn s).mem.readSize .q ((beforeReturn s).regs.get .rsp)) = true := by
    rw [inMem, readyStack]
    exact target
  have finished : step ⟨.ret, 1⟩ (beforeReturn s) = returned s := by
    simp [X86.step, Cpu.stopped, readyLive, Cpu.readMem, Cpu.setReg, Value.writeView, readyTarget, returned]
  have pops : X86.run (reloads.map Crypto.HMACSHA256.X86_64.popInstruction) s = beforeReturn s := by
    have popLive (t : Cpu) (slot : GPR × Nat) : (restoreSlot t slot).ms = t.ms := rfl
    simp only [beforeReturn, reloads, X86.run, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      pop_step _ _ live, pop_step, popLive, live]
  change X86.run (reloads.map Crypto.HMACSHA256.X86_64.popInstruction ++ [⟨.ret, 1⟩]) s = _
  rw [show X86.run (reloads.map Crypto.HMACSHA256.X86_64.popInstruction ++ [⟨.ret, 1⟩]) s =
      step ⟨.ret, 1⟩ (X86.run (reloads.map Crypto.HMACSHA256.X86_64.popInstruction) s) from by
        simp [X86.run, List.foldl_append], pops]
  exact finished

end Crypto.BlsFp2MulFpStandard.X86_64
