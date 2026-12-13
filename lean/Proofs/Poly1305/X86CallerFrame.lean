import Proofs.Poly1305.X86Linked
import Proofs.HMACSHA256.X86FrameMemory
import Proofs.HMACSHA256.X86Return

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers pushedMemory savedBase
  returnCode restoredState return_run)

def callerEnter (bytes : Word) (len : Nat) : List Instr :=
  saveSlots.map (fun (reg, width) => ⟨.push .q (.reg reg), width⟩) ++
    [⟨.bin .sub .q (.reg .rsp) (.imm bytes), len⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem caller_frames_checked :
    checkFragment macInstructions 0 (callerEnter 104#64 4) = true ∧
    checkFragment macInstructions 0xc1 (returnCode 104#64 4) = true ∧
    checkFragment encryptInstructions 0 (callerEnter 168#64 7) = true ∧
    checkFragment encryptInstructions 0x183 (returnCode 168#64 7) = true ∧
    checkFragment decryptInstructions 0 (callerEnter 168#64 7) = true ∧
    checkFragment decryptInstructions 0x1a2 (returnCode 168#64 7) = true := by decide +kernel

def callerStack (s : Cpu) (bytes : Word) : Word := s.regs.get .rsp - 48#64 - bytes

def enteredCaller (s : Cpu) (bytes : Word) (len : Nat) : Cpu :=
  let saved := saveSlots.foldl saveRegister s
  { saved with
    regs := saved.regs.set .rsp (callerStack s bytes)
    flags := Flags.sub .q (saved.regs.get .rsp) bytes saved.flags
    rip := saved.rip + BitVec.ofNat 64 len }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem caller_enter_execution (s : Cpu) (size : Word) (len : Nat) (live : s.ms = none) :
    execute (callerEnter size len) s = enteredCaller s size len := by
  let saved := saveSlots.foldl saveRegister s
  have savedLive : saved.ms = none := live
  have savedStack : saved.regs.get .rsp = s.regs.get .rsp - 48#64 := by
    simp only [saved, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, Regs.get_set_same, BitVec.sub_sub]
    rfl
  rw [callerEnter, execute_append]
  change step ⟨.bin .sub .q (.reg .rsp) (.imm size), len⟩
    (X86.run (saveSlots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) s) = _
  rw [run_save_registers _ _ live, step_sub_reg_imm _ _ _ savedLive]
  have finalSP : saved.regs.get .rsp - size = callerStack s size := by rw [savedStack, callerStack]
  change { saved with regs := saved.regs.set .rsp _, flags := _, rip := _ } = enteredCaller s size len
  simp [enteredCaller, Cpu.getReg, Value.writeView_q, Flags.subResult, Value.trunc_q, finalSP, saved]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem entered_caller_state (s : Cpu) (bytes : Word) (len : Nat) :
    let out := enteredCaller s bytes len
    out.ms = s.ms ∧ out.rip = s.rip + (10#64 + BitVec.ofNat 64 len) ∧
      out.regs = s.regs.set .rsp (callerStack s bytes) ∧ out.mem = pushedMemory s 6 := by
  have memory := Crypto.HMACSHA256.X86_64.frame_saved_memory .entry s
  have mem : (saveSlots.foldl saveRegister s).mem = pushedMemory s 6 := memory
  refine ⟨rfl, ?_, ?_, mem⟩
  · simp [enteredCaller, saveSlots, saveRegister, BitVec.add_assoc]
  · simp (config := {decide := true}) [enteredCaller, saveSlots, saveRegister, Regs.set_set_same]

theorem caller_leave_execution (s : Cpu) (bytes : Word) (len : Nat) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + bytes + 48#64)) = true) :
    execute (returnCode bytes len) s = restoredState s bytes len :=
  return_run s bytes len live target

end Crypto.Poly1305.X86_64
