import Proofs.BlsG1Neg.X86ActualPrefix
import Proofs.BlsG1Neg.X86Frame

namespace Crypto.BlsG1Neg.X86Profiles
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256.X86_64 (return_run restored_stack_and_link restored_register restored_status restored_live)
open Crypto.BlsG1Neg.X86_64 (clearStatus status_effect)

structure Returned (ready out : Cpu) : Prop where
  status : out.regs.get .rax = 0#64
  stack : out.regs.get .rsp = ready.regs.get .rsp + 112#64
  link : out.rip = ready.mem.readSize .q (ready.regs.get .rsp + 104#64)
  memory : out.mem = ready.mem
  live : out.ms = ready.ms
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) =
    ready.mem.readSize .q (ready.regs.get .rsp + 56#64 + BitVec.ofNat 64 (8 * (5 - i.val)))

theorem frame_exit (ready : Cpu) (live : ready.ms = none)
    (canonicalLink : canonical (ready.mem.readSize .q (ready.regs.get .rsp + 104#64)) = true) :
    Returned ready (execute afterCall ready) := by
  let status := clearStatus ready
  have rsp : status.regs.get .rsp = ready.regs.get .rsp := by
    simp (config := {decide := true}) [status, clearStatus, Regs.get_set_ne]
  have valid : canonical (status.mem.readSize .q (status.regs.get .rsp + 56#64 + 48#64)) = true := by
    rw [rsp, BitVec.add_assoc]
    exact canonicalLink
  have readyStatus : status.ms = none := live
  change Returned ready (execute (Crypto.HMACSHA256.X86_64.returnCode 56#64 4)
    (step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ ready))
  rw [status_effect ready live]
  change Returned ready (X86.run (Crypto.HMACSHA256.X86_64.returnCode 56#64 4) status)
  rw [return_run _ _ _ readyStatus valid]
  obtain ⟨stack, ip, memory⟩ := restored_stack_and_link status 56#64 4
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

#print axioms frame_exit
end Crypto.BlsG1Neg.X86Profiles
