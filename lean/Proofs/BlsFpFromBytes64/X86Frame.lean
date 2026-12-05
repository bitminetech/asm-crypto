import Proofs.BlsFpFromBytes64.X86Decode

namespace Crypto.BlsFpFromBytes64.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move_effect)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers q_trunc)

def pushed (s : Cpu) : Cpu := saveSlots.foldl saveRegister s

def reserved (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rsp (s.regs.get .rsp - 152#64)
           flags := Flags.sub .q (s.regs.get .rsp) 152#64 s.flags
           rip := s.rip + 7#64 }

def captured (s : Cpu) : Cpu :=
  let t := reserved (pushed s)
  { t with regs := t.regs.set .rbx (t.regs.get .rdi)
           rip := t.rip + 3#64 }

theorem reserve_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 152), 7⟩ s = reserved s := by
  rw [step_sub_reg_imm _ _ _ live, Value.writeView_q, q_trunc]
  simp [reserved, Cpu.getReg, Flags.subResult]

set_option maxHeartbeats 2000000 in
theorem capture_effect (s : Cpu) (live : s.ms = none) :
    execute capture s = captured s := by
  have runLive : (pushed s).ms = none := live
  have reserveLive : (reserved (pushed s)).ms = none := live
  rw [capture, Crypto.Poly1305.X86_64.execute_append]
  change step _ (step _ (X86.run _ s)) = _
  rw [run_save_registers _ _ live, ← pushed, reserve_effect _ runLive, move_effect _ _ _ reserveLive]
  rfl

theorem captured_stack (s : Cpu) :
    (captured s).regs.get .rsp = s.regs.get .rsp - 200#64 := by
  simp only [captured, reserved, pushed, saveSlots, List.foldl_cons, List.foldl_nil,
    saveRegister, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsp),
    BitVec.sub_sub, BitVec.reduceAdd]

theorem captured_source (s : Cpu) : (captured s).regs.get .rsi = s.regs.get .rsi := by
  simp [captured, reserved, pushed, saveSlots, saveRegister, Regs.get_set_ne]

theorem captured_destination (s : Cpu) : (captured s).regs.get .rbx = s.regs.get .rdi := by
  simp [captured, reserved, pushed, saveSlots, saveRegister, Regs.get_set_ne]

theorem captured_pc (s : Cpu) : (captured s).rip = s.rip + 20#64 := by
  simp only [captured, reserved, pushed, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister,
    BitVec.add_assoc, BitVec.reduceAdd]

end Crypto.BlsFpFromBytes64.X86_64
