import Proofs.P256PointLoad.X86Entry
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.HMACSHA256.X86_64 (enteredFrame entered_frame_register entered_frame_stack entered_frame_pc entered_frame_live
  frame_saved_memory savedBase pushedMemory frame_saved_outside frame_saved_word run_save_registers allocate_frame saveSlots
  return_run restoredState restored_stack_and_link restored_register restored_status restored_live)

set_option maxRecDepth 14000
set_option maxHeartbeats 8000000

def tagDispatch (s : Cpu) : Cpu := execute (enter ++ setup ++ testTag) s

theorem save_effect (s : Cpu) (live : s.ms = none) : execute enter s = enteredFrame .finish s := by
  unfold enter Crypto.HMACSHA256.X86_64.saveCode
  rw [execute_append]
  change step (Crypto.HMACSHA256.X86_64.allocate .finish)
    (X86.run (saveSlots.map fun (r, n) => ⟨.push .q (.reg r), n⟩) s) = _
  rw [run_save_registers _ _ live]
  have proceeds : (saveSlots.foldl Crypto.HMACSHA256.X86_64.saveRegister s).ms = none :=
    (entered_frame_live .finish s).trans live
  exact allocate_frame .finish _ proceeds

structure EntryEffect (s t : Cpu) : Prop where
  key : t.regs.get .rbp = s.regs.get .rdi
  output : t.regs.get .rbx = s.regs.get .rsi
  constants : t.regs.get .r15 = s.rip + 0x1618#64
  status : t.regs.get .rax = 5#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 184#64
  memory : t.mem = (enteredFrame .finish s).mem
  pc : t.rip = s.rip + (if s.mem.read (s.regs.get .rdi) = 4#8 then 45#64 else 494#64)
  live : t.ms = none

theorem tag_dispatch_effect (s : Cpu) (live : s.ms = none)
    (separateTag : 48 ≤ (s.regs.get .rdi - savedBase s).toNat)
    (rejectAddress : canonical (s.rip + 494#64) = true) : EntryEffect s (tagDispatch s) := by
  let frame := enteredFrame .finish s
  let prepared := execute setup frame
  have prep := setup_effect frame ((entered_frame_live _ s).trans live)
  have inRegister : prepared.regs.get .rbp = s.regs.get .rdi := prep.input.trans (entered_frame_register _ _ _ (by decide))
  have outRegister : prepared.regs.get .rbx = s.regs.get .rsi := prep.output.trans (entered_frame_register _ _ _ (by decide))
  have pc : prepared.rip = s.rip + 35#64 := by
    rw [prep.pc, entered_frame_pc, BitVec.add_assoc]
    rfl
  have reject : canonical (prepared.rip + 459#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact rejectAddress
  have decision := tag_decision prepared prep.live reject
  have tag : prepared.mem.read (prepared.regs.get .rbp) = s.mem.read (s.regs.get .rdi) := by
    rw [inRegister, prep.memory]
    exact frame_saved_outside .finish s _ separateTag
  have startStack : prepared.regs.get .rsp = s.regs.get .rsp - 184#64 := by
    rw [prep.stack, entered_frame_stack, BitVec.sub_sub]
    rfl
  unfold tagDispatch
  rw [execute_append, execute_append, save_effect s live]
  refine ⟨?_, ?_, ?_, ?_, ?_, decision.memory.trans prep.memory, ?_, decision.live⟩
  · rw [decision.registers, inRegister]
  · rw [decision.registers, outRegister]
  · rw [decision.registers, prep.pool, entered_frame_pc, BitVec.add_assoc]
    rfl
  · rw [decision.registers, prep.code]
  · rw [decision.registers, startStack]
  · rw [decision.pc, pc, tag]
    split <;> simp only [BitVec.add_assoc] <;> rfl

end Crypto.P256.PointLoad.X86_64
