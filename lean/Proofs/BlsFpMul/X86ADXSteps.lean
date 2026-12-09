import Proofs.BlsFpMul.X86ADXCode
import X86.Theorems

namespace Crypto.BlsFpMul.X86_64.ADX

open X86

theorem mulx_memory (s : Cpu) (source : Ea) (len : Nat) (live : s.ms = none)
    (unlocked : source.lock = false) :
    X86.step ⟨.mulx .q .rbp .rax (.mem source), len⟩ s =
      (let nr := s.rip + BitVec.ofNat 64 len
       let p := Value.mulPair .q (s.getReg .q .rdx) (s.readOperand .q nr (.mem source))
       ((s.setReg .q .rax p.1).setReg .q .rbp p.2).setRip nr) := by
  simp [X86.step, Cpu.stopped, live, unlocked, Operand.locked]

theorem adcx_register (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    X86.step (carry false dst src) s =
      ((s.setFlags { s.flags with cf := Flags.adcCF .q (s.getReg .q dst) (s.getReg .q src) s.flags.cf }).setReg .q dst
        (Flags.adcResult .q (s.getReg .q dst) (s.getReg .q src) s.flags.cf)).setRip (s.rip + 6#64) := by
  exact step_adcx_reg live dst src (Or.inr rfl)

theorem adox_register (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    X86.step (carry true dst src) s =
      ((s.setFlags { s.flags with of := Flags.adcCF .q (s.getReg .q dst) (s.getReg .q src) s.flags.of }).setReg .q dst
        (Flags.adcResult .q (s.getReg .q dst) (s.getReg .q src) s.flags.of)).setRip (s.rip + 6#64) := by
  exact step_adox_reg live dst src (Or.inr rfl)

end Crypto.BlsFpMul.X86_64.ADX
