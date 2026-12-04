import Proofs.BlsG1Neg.X86Code

namespace Crypto.BlsG1Neg.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256.X86_64 (enteredFrame enter_frame entered_frame_register entered_frame_stack
  entered_frame_pc entered_frame_live prologue_decoded return_run restored_stack_and_link restored_register restored_status restored_live)

def framed (s : Cpu) : Cpu :=
  let frame := enteredFrame .key s
  {frame with
    regs := (frame.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)
    rip := s.rip + 20#64}

private theorem move_effect (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (move dst src) s =
      {s with regs := s.regs.set dst (s.regs.get src), rip := s.rip + 3#64} := by
  unfold move
  rw [step_mov_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q, Value.writeView_q]

theorem frame_enter (s : Cpu) (live : s.ms = none) : execute entry s = framed s := by
  rw [entry, execute_append]
  have saved : execute (Crypto.HMACSHA256.X86_64.saveCode .key) s = enteredFrame .key s := by
    have proof := enter_frame .key s live
    unfold Crypto.HMACSHA256.X86_64.runRange at proof
    rw [prologue_decoded .key] at proof
    change some (execute (Crypto.HMACSHA256.X86_64.saveCode .key) s) = some (enteredFrame .key s) at proof
    exact Option.some.inj proof
  rw [saved]
  have active := (entered_frame_live .key s).trans live
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rbx .rdi active, move_effect _ .rbp .rsi (by exact active)]
  simp (config := {decide := true}) [framed, entered_frame_register, entered_frame_pc,
    Regs.get_set_ne, BitVec.add_assoc]

def clearStatus (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rax 0#64, rip := s.rip + 5#64}

theorem status_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ s = clearStatus s := by
  rw [step_mov_reg_imm _ _ _ live]
  rfl

structure Returned (ready out : Cpu) : Prop where
  status : out.regs.get .rax = 0#64
  stack : out.regs.get .rsp = ready.regs.get .rsp + 64#64
  link : out.rip = ready.mem.readSize .q (ready.regs.get .rsp + 56#64)
  memory : out.mem = ready.mem
  live : out.ms = ready.ms
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) =
    ready.mem.readSize .q (ready.regs.get .rsp + 8#64 + BitVec.ofNat 64 (8 * (5 - i.val)))

theorem frame_exit (ready : Cpu) (live : ready.ms = none)
    (canonicalLink : canonical (ready.mem.readSize .q (ready.regs.get .rsp + 56#64)) = true) :
    Returned ready (execute afterCall ready) := by
  let status := clearStatus ready
  have rsp : status.regs.get .rsp = ready.regs.get .rsp := by
    simp (config := {decide := true}) [status, clearStatus, Regs.get_set_ne]
  have valid : canonical (status.mem.readSize .q (status.regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [rsp, BitVec.add_assoc]
    exact canonicalLink
  have readyStatus : status.ms = none := live
  change Returned ready (execute (Crypto.HMACSHA256.X86_64.returnCode 8#64 4)
    (step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ ready))
  rw [status_effect ready live]
  change Returned ready (X86.run (Crypto.HMACSHA256.X86_64.returnCode 8#64 4) status)
  rw [return_run _ _ _ readyStatus valid]
  obtain ⟨stack, ip, memory⟩ := restored_stack_and_link status 8#64 4
  refine ⟨?_, ?_, ?_, memory, restored_live _ _ _, ?_⟩
  · rw [restored_status]
    change (ready.regs.set .rax 0#64).get .rax = 0#64
    exact Regs.get_set_same _ _ _
  · rw [stack, rsp, BitVec.add_assoc]
    rfl
  · rw [ip, rsp, BitVec.add_assoc]
    rfl
  · intro i
    rw [restored_register, rsp]
    rfl

end Crypto.BlsG1Neg.X86_64
