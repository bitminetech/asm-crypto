import Proofs.BlsFastAggregateVerifyCached.X86Capture
import Proofs.HMACSHA256.X86Return

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode restored_stack_and_link restored_live restored_status)

def finish := returnCode 328#64 7

theorem return_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 328#64 + 48#64)) = true) :
    let out := execute finish s
    out.regs.get .rax = s.regs.get .rax ∧
    out.regs.get .rsp = s.regs.get .rsp + 328#64 + 48#64 + 8#64 ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp + 328#64 + 48#64) ∧
    out.mem = s.mem ∧ out.ms = none := by
  dsimp only [finish]
  rw [Crypto.Poly1305.X86_64.caller_leave_execution s 328#64 7 live target]
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link s 328#64 7
  exact ⟨restored_status .., by rw [sp]; bv_omega, pc, memory, (restored_live ..).trans live⟩

theorem return_saved (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 328#64 + 48#64)) = true)
    (i : Fin 6) :
    (execute finish s).regs.get (Crypto.X86_64.savedReg i) =
      s.mem.readSize .q (s.regs.get .rsp + 328#64 + BitVec.ofNat 64 (8 * (5 - i.val))) := by
  rw [finish, Crypto.Poly1305.X86_64.caller_leave_execution s 328#64 7 live target,
    Crypto.HMACSHA256.X86_64.restored_register]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem finish_code (adx : Bool) : finish = ((code adx).drop 253).take 8 := by cases adx <;> decide +kernel

#print axioms return_effect
#print axioms return_saved
#print axioms finish_code

end Crypto.BlsFastAggregateVerifyCached.X86_64
