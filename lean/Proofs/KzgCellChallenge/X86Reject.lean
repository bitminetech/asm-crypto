import Proofs.HMACSHA256.X86Entry
import Proofs.KzgCellChallenge.X86Capacity

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace Crypto.Kzg.CellChallenge.X86_64.Qualified
open X86

theorem short_result (s : Cpu) (live : s.ms = none)
    (returnable : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    run shortOps s =
      { s with
        regs := (s.regs.set .rax 1#64).set .rsp (s.regs.get .rsp + 8#64)
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
  have ret (t : Cpu) (awake : t.ms = none)
      (safe : canonical (t.mem.readSize .q (t.regs.get .rsp)) = true) :
      step ⟨.ret, 1⟩ t = { t with
        regs := t.regs.set .rsp (t.regs.get .rsp + 8#64)
        rip := t.mem.readSize .q (t.regs.get .rsp) } := by
    simp [step, Cpu.stopped, awake, Cpu.readMem, Cpu.setReg, Value.writeView, safe]
  simp only [shortOps, run, List.foldl_cons, List.foldl_nil]
  rw [Crypto.HMACSHA256.X86_64.set_buffer_status _ live, ret _ (by exact live)]
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · simpa (config := {decide := true}) [Regs.get_set_ne] using returnable

theorem short_execution (s : Cpu) (live : s.ms = none)
    (safe : canonical (s.rip + 64#64) = true)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (small : (s.mem.readSize .q (s.regs.get .rsi)).toNat < (required s).toNat) :
    let checked := run checkOps s
    let out := run shortOps checked
    checked.rip = s.rip + 46#64 ∧ out.regs.get .rax = 1#64 ∧ out.mem = s.mem ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.ms = none ∧ out.flags.df = s.flags.df := by
  have h := guard_effect s live safe
  dsimp only
  rw [short_result _ h.live (by rw [h.memory, h.stack]; exact ret)]
  simp (config := {decide := true}) [h.pc, Nat.not_le.mpr small, h.memory, h.stack, h.live,
    h.direction, Regs.get_set_ne, Regs.get_set_same]

#print axioms short_execution
end Crypto.Kzg.CellChallenge.X86_64.Qualified
