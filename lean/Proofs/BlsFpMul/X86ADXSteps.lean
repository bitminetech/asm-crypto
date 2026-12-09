import Proofs.BlsFpMul.X86ADXCode
import X86.Theorems
import Proofs.Poly1305.X86Emit
import Proofs.Poly1305.X86BlockMultiply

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

open Crypto.Poly1305 (Word addWord mulWords)
open Crypto.ChaCha20.X86_64 (execute)

private theorem unsigned_product (a b : Word) : Value.mulPair .q a b = mulWords a b := by
  refine Prod.ext ?_ ?_
  · apply BitVec.eq_of_toNat_eq
    simp [Value.mulPair, Value.uval, mulWords, Crypto.Poly1305.radix, Size.bits]
  · simp [Value.mulPair, Value.uval, mulWords, Crypto.Poly1305.radix, Size.bits]

private theorem carry_value (a b : Word) (c : Bool) : Flags.adcCF .q a b c = (addWord a b c).2 := by
  have h := Crypto.Poly1305.X86_64.adc_carry a b c (default : Flags)
  simpa only [Flags.adc] using h

theorem column_effect (s : Cpu) (source : Ea) (len : Nat) (lo hi : GPR)
    (live : s.ms = none) (unlocked : source.lock = false)
    (loRax : lo ≠ .rax) (loRbp : lo ≠ .rbp) (hiRax : hi ≠ .rax) (hiRbp : hi ≠ .rbp) (different : hi ≠ lo) :
    let p := mulWords (s.regs.get .rdx) (s.readOperand .q (s.rip + BitVec.ofNat 64 len) (.mem source))
    let l := addWord (s.regs.get lo) p.1 s.flags.cf
    let h := addWord (s.regs.get hi) p.2 s.flags.of
    let out := execute (column ⟨.mulx .q .rbp .rax (.mem source), len⟩ lo hi) s
    out.regs.get lo = l.1 ∧ out.regs.get hi = h.1 ∧ out.flags.cf = l.2 ∧ out.flags.of = h.2 ∧
      out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [column, execute, mulx_memory, adcx_register, adox_register,
    live, unlocked, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.getReg, Value.trunc_q, Value.writeView_q,
    Regs.get_set_same, Regs.get_set_ne, loRax, loRbp, hiRax, hiRbp, different,
    Ne.symm loRax, Ne.symm loRbp, Ne.symm hiRax, Ne.symm hiRbp, Ne.symm different,
    unsigned_product, Crypto.Poly1305.X86_64.adc_word, carry_value]


theorem column_frame (s : Cpu) (source : Ea) (len : Nat) (lo hi : GPR)
    (live : s.ms = none) (unlocked : source.lock = false) :
    let out := execute (column ⟨.mulx .q .rbp .rax (.mem source), len⟩ lo hi) s
    out.rip = s.rip + BitVec.ofNat 64 (len + 12) ∧
      ∀ r, r ≠ .rax → r ≠ .rbp → r ≠ lo → r ≠ hi → out.regs.get r = s.regs.get r := by
  constructor
  · simp (config := {decide := true}) [column, execute, mulx_memory, adcx_register, adox_register,
      live, unlocked, Cpu.setReg, Cpu.setFlags, Cpu.setRip, BitVec.add_assoc, ← BitVec.ofNat_add]
  · intro r a b c d
    simp (config := {decide := true}) [column, execute, mulx_memory, adcx_register, adox_register,
      live, unlocked, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get_set_ne,
      Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]


end Crypto.BlsFpMul.X86_64.ADX
