import Proofs.BlsFpPow.X86StandardReturn

namespace Crypto.BlsFpPow.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.BlsFpPow.X86_64.Standard.StandardCall (ReadSame)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState return_run restored_status)

def zeroStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def cleared (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rax 0#64, rip := s.rip + 2#64
          flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
          oracle := {s.oracle with cursor := s.oracle.cursor + 1}}

theorem clear_effect (s : Cpu) (live : s.ms = none) : step zeroStatus s = cleared s := by
  rw [zeroStatus, step_xor_reg_reg _ _ _ live]
  simp [cleared, Value.trunc, Value.writeView, Size.mask]

theorem status_site (accelerated : Bool) : checkedFragment accelerated 742 [zeroStatus] = true := by
  cases accelerated <;> decide +kernel

theorem status_exact {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu}
    (pc : s.rip = base + 742#64) (live : s.ms = none) (code : loaded (instructions accelerated) base s) :
    WrapperReplay accelerated base c.authority s (publicEvents [zeroStatus] s) (cleared s) ∧
    (cleared s).rip = base + 744#64 ∧ (cleared s).regs.get .rax = 0#64 ∧
    (cleared s).regs.get .rsp = s.regs.get .rsp ∧ (cleared s).mem = s.mem ∧ (cleared s).ms = none := by
  have effect := clear_effect s live
  have run := replay_fragment_events (status_site accelerated) pc code c.wrapperRights
    (show DataGrants c.authority [zeroStatus] s from ⟨⟨[], rfl, by simp⟩, trivial⟩)
    (by change (step zeroStatus s).ms = none; rw [effect]; exact live)
  refine ⟨effect ▸ run, ?_, ?_, ?_, rfl, live⟩
  · simp [cleared, pc, BitVec.add_assoc]
  · simp [cleared, Regs.get_set_same]
  · simp [cleared, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]

theorem finish_status_exact {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu}
    (pc : s.rip = base + 742#64) (sp : s.regs.get .rsp = Crypto.BlsFpPow.X86_64.localStack c.cpu)
    (live : s.ms = none) (code : loaded (instructions accelerated) base s)
    (link : ReadSame s.mem c.cpu.mem (returnArea c.cpu)) (saved : SavedIntact c.cpu s.mem) :
    WrapperReplay accelerated base c.authority s
      (publicEvents [zeroStatus] s ++ publicEvents (returnCode 824#64 7) (cleared s))
      (execute (returnCode 824#64 7) (cleared s)) ∧
      Returned c.cpu s (execute (returnCode 824#64 7) (cleared s)) ∧
      (execute (returnCode 824#64 7) (cleared s)).regs.get .rax = 0#64 := by
  obtain ⟨before, position, status, stack, memory, active⟩ := status_exact c pc live code
  have stack' : (cleared s).regs.get .rsp = Crypto.BlsFpPow.X86_64.localStack c.cpu := stack.trans sp
  obtain ⟨after, result⟩ := finish_call_exact c position stack' active (before.keeps_code c.wrapperRights code)
    (memory.symm ▸ link) (memory.symm ▸ saved)
  have target : canonical ((cleared s).mem.readSize .q ((cleared s).regs.get .rsp + 824#64 + 48#64)) = true := by
    rw [return_address c stack', return_word c _ (memory.symm ▸ link)]
    exact c.returnTarget
  have same : (execute (returnCode 824#64 7) (cleared s)).regs.get .rax = 0#64 := by
    change (X86.run (returnCode 824#64 7) (cleared s)).regs.get .rax = 0#64
    rw [return_run _ _ _ active target, restored_status, status]
  refine ⟨before.append after, ?_, same⟩
  exact ⟨result.pc, result.stack, result.memory.trans memory, result.live, result.saved⟩

end Crypto.BlsFpPow.X86_64.Standard
