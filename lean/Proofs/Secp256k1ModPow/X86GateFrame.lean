import Proofs.Secp256k1ModPow.X86Control
import Proofs.X25519Invert.X86RoundFrame
import Proofs.AES128CTR.X86SboxRegisters

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move execute_live_before)
open Crypto.AES128CTR.X86_64 (keepsRegister keeps_register)
open Crypto.X25519.Invert.X86_64 (selectLimb shiftByCL testLowBit shiftImmediate_keeps shiftCL_keeps test_regs jcc_regs)

theorem gate_register {s : Cpu} (r : GPR) (ax : r ≠ .rax) (cx : r ≠ .rcx)
    (live : (execute examineBit s).ms = none) : (execute examineBit s).regs.get r = s.regs.get r := by
  have step_keeps (t : Cpu) (op : Instr) (whereAt : op ∈ examineBit) (ok : t.ms = none) :
      (step op t).regs.get r = t.regs.get r := by
    simp only [examineBit, List.mem_cons, List.not_mem_nil, or_false] at whereAt
    rcases whereAt with eq | eq | eq | eq | eq | eq | eq <;> subst op
    · exact keeps_register t r _ (by simpa [move, keepsRegister] using ax.symm)
    · exact shiftImmediate_keeps t ok r ax
    · exact keeps_register t r _ (by simpa [exponentLoad, exponentOperand, keepsRegister] using ax.symm)
    · exact keeps_register t r _ (by simpa [countMove, keepsRegister] using cx.symm)
    · exact shiftCL_keeps t ok r ax
    · exact congrArg (fun regs : Regs => regs.get r) (test_regs t ok)
    · exact congrArg (fun regs : Regs => regs.get r) (jcc_regs t .e 21 ok)
  have follow (ops : List Instr) (start : Cpu) (contained : ∀ k ∈ ops, k ∈ examineBit)
      (done : (execute ops start).ms = none) : (execute ops start).regs.get r = start.regs.get r := by
    induction ops generalizing start with
    | nil => rfl
    | cons i rest ih =>
      have available := execute_live_before (i :: rest) start done
      have first := step_keeps start i (contained i List.mem_cons_self) available
      have later := ih (step i start) (fun _ h => contained _ (List.mem_cons_of_mem _ h)) done
      exact later.trans first
  exact follow _ _ (fun _ h => h) live

end Crypto.Secp256k1.ModPow.X86_64
