import Proofs.BlsG1Neg.X86ActualPrefix
import Proofs.BlsG1Neg.X86Frame

namespace Crypto.BlsG1Neg.X86Profiles
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256.X86_64 (releaseFrame release_step)
open Crypto.BlsG1Neg.X86_64 (clearStatus status_effect)

structure Returned (ready out : Cpu) : Prop where
  status : out.regs.get .rax = 0#64
  stack : out.regs.get .rsp = ready.regs.get .rsp + 64#64
  link : out.rip = ready.mem.readSize .q (ready.regs.get .rsp + 56#64)
  memory : out.mem = ready.mem
  live : out.ms = ready.ms
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = ready.regs.get (savedReg i)

theorem frame_exit (ready : Cpu) (live : ready.ms = none)
    (canonicalLink : canonical (ready.mem.readSize .q (ready.regs.get .rsp + 56#64)) = true) :
    Returned ready (execute afterCall ready) := by
  simp only [afterCall, execute, List.foldl_cons, List.foldl_nil]
  rw [status_effect _ live, release_step _ _ _ (by exact live)]
  have target : canonical ((releaseFrame (clearStatus ready) 56 4).mem.readSize .q
      ((releaseFrame (clearStatus ready) 56 4).regs.get .rsp)) = true := by
    simpa (config := {decide := true}) [releaseFrame, clearStatus, Cpu.setReg, Cpu.readMem, Value.writeView_q, Regs.get_set_ne, Regs.get_set_same] using canonicalLink
  rw [step_ret_taken (by exact live) (show canonical ((releaseFrame (clearStatus ready) 56 4).readMem .q
    ((releaseFrame (clearStatus ready) 56 4).regs.get .rsp)) = true from target)]
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_⟩
  · simp (config := {decide := true}) [releaseFrame, clearStatus, Cpu.setReg, Cpu.readMem, Value.writeView_q, Regs.get_set_ne, Regs.get_set_same]
  · simp (config := {decide := true}) [releaseFrame, clearStatus, Cpu.setReg, Cpu.readMem, Value.writeView_q, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]
  · simp (config := {decide := true}) [releaseFrame, clearStatus, Cpu.setReg, Cpu.readMem, Value.writeView_q, Regs.get_set_ne, Regs.get_set_same]
  · intro ⟨i, bound⟩
    interval_cases i <;> simp (config := {decide := true})
      [releaseFrame, clearStatus, Cpu.setReg, Cpu.readMem, Value.writeView_q, savedReg, Regs.get_set_ne, Regs.get_set_same]

#print axioms frame_exit
end Crypto.BlsG1Neg.X86Profiles
