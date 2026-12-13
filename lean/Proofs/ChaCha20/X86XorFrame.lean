import Proofs.ChaCha20.X86XorIteration
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.HMACSHA256.X86_64 (HmacRoutine enteredFrame restoredState)

def streamSetup (s : Cpu) : Cpu := execute inputSetup (enteredFrame .entry s)

theorem prologue_effect (s : Cpu) (live : s.ms = none) : execute xorEnter s = streamSetup s := by
  have saved := Crypto.HMACSHA256.X86_64.enter_frame .entry s live
  simp only [Crypto.HMACSHA256.X86_64.runRange, Crypto.HMACSHA256.X86_64.prologue_decoded,
    Option.map_some, Option.some.injEq] at saved
  change execute xorEnter s = _
  unfold xorEnter streamSetup
  simp only [execute, List.foldl_append]
  change execute inputSetup (X86.run (Crypto.HMACSHA256.X86_64.saveCode .entry) s) = _
  rw [saved]
  rfl

def installedArgs (s : Cpu) : Regs :=
  (((((s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set .r12
    (((s.regs.get .rdx).setWidth 32).setWidth 64)).set .r13 (s.regs.get .rcx)).set
    .r14 (s.regs.get .r8)).set .r15 (s.regs.get .r9)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2700000 in
theorem stream_setup_effect (s : Cpu) (live : s.ms = none) :
    execute inputSetup s = {s with regs := installedArgs s, rip := s.rip + 18#64} := by
  change step (move .r15 .r9) (step (move .r14 .r8) (step (move .r13 .rcx)
    (step (move .r12 .rdx .d) (step (move .rbp .rsi) (step (move .rbx .rdi) s))))) = _
  simp (disch := exact live) only [move_q, move_d]
  simp (config := { decide := true }) [installedArgs, BitVec.add_assoc]

theorem xor_success_projections (s : Cpu) (live : s.ms = none) :
    let t := step xorSuccess s
    t.ms = none ∧ t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rax = 0#64 := by
  simp (config := { decide := true }) [xorSuccess, step, Cpu.stopped, live, Cpu.readOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.writeOperand, Value.trunc, Value.writeView,
    Regs.get_set_ne, Size.mask, Cpu.undefBit, Cpu.setFlags]

theorem epilogue_effect (s : Cpu) (live : s.ms = none)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp + 120#64)) = true) :
    execute xorReturn s = restoredState (step xorSuccess s) 72#64 4 := by
  have ⟨running, memory, sp, _⟩ := xor_success_projections s live
  change X86.run (Crypto.HMACSHA256.X86_64.returnCode 72#64 4) (step xorSuccess s) = _
  apply Crypto.HMACSHA256.X86_64.return_run _ _ _ running
  rw [memory, sp, BitVec.add_assoc]
  exact link

end Crypto.ChaCha20.X86_64
