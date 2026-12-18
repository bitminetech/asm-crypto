import Proofs.Poly1305.X86CallerFrame
import Proofs.HMACSHA256.X86Return

set_option autoImplicit false
set_option maxRecDepth 20000
namespace Crypto.BlsMiller.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (caller_leave_execution execute_append)
open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState restored_stack_and_link restored_register
  restored_live restored_status)

def zero : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def epilogue (frame : Val) : List Instr := [zero] ++ returnCode frame 7

structure Returned (entry before out : Cpu) : Prop where
  status : out.regs.get .rax = 0#64
  link : out.rip = entry.mem.readSize .q (entry.regs.get .rsp)
  stack : out.regs.get .rsp = entry.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = entry.regs.get (savedReg i)
  memory : out.mem = before.mem

theorem restore (entry s : Cpu) (frame : Val) (live : s.ms = none)
    (stack : s.regs.get .rsp + frame = entry.regs.get .rsp - 48#64)
    (link : s.mem.readSize .q (entry.regs.get .rsp) = entry.mem.readSize .q (entry.regs.get .rsp))
    (target : canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true)
    (words : ∀ i : Fin 6, s.mem.readSize .q
      (entry.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val))) = entry.regs.get (savedReg i)) :
    Returned entry s (execute (epilogue frame) s) := by
  let u := step zero s
  have set : step zero s =
    {s with
      regs := s.regs.set .rax 0,
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := {s.oracle with cursor := s.oracle.cursor+1},
      rip := s.rip+2#64} := by
    rw [zero, step_xor_reg_reg .d .rax .rax (by exact live)]
    simp [Value.writeView, Value.trunc]
  have sp : u.regs.get .rsp + frame = entry.regs.get .rsp - 48#64 := by
    rw [show u = _ from set, Regs.get_set_ne _ _ _ _ (by decide)]
    exact stack
  have same : u.mem = s.mem := by rw [show u = _ from set]
  have running : u.ms = none := (congrArg Cpu.ms set).trans live
  have back : u.regs.get .rsp + frame + 48#64 = entry.regs.get .rsp := by
    rw [sp, BitVec.sub_add_cancel]
  have safe : canonical (u.mem.readSize .q (u.regs.get .rsp + frame + 48#64)) = true := by
    rw [back, same, link]
    exact target
  have eq : execute (epilogue frame) s = restoredState u frame 7 := by
    rw [epilogue, execute_append]
    exact caller_leave_execution u frame 7 running safe
  rw [eq]
  have cleared : u.regs.get .rax = 0#64 := by rw [show u = _ from set]; rfl
  clear_value u
  obtain ⟨rsp, pc, mem⟩ := restored_stack_and_link u frame 7
  refine ⟨?_, ?_, ?_, (restored_live ..).trans running, ?_, mem.trans same⟩
  · rw [restored_status]
    exact cleared
  · rw [pc, back, same, link]
  · rw [rsp, sp]
    bv_omega
  · intro i
    rw [restored_register, sp, same]
    exact words i

#print axioms restore

end Crypto.BlsMiller.X86_64
