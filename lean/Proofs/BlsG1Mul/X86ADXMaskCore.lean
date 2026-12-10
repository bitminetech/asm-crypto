import Proofs.BlsG1Mul.X86ADXSelect

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (q_trunc)

def maskCore : List Instr :=
  [⟨.bin .xor .q (.reg .rcx) (.reg .rdx), 3⟩,
   ⟨.bin .and .q (.reg .rcx) (.reg .rax), 3⟩,
   ⟨.bin .xor .q (.reg .rdx) (.reg .rcx), 3⟩]

theorem mask_core_image : (selectRound.drop 2).take 3 = maskCore := by
  rw [select_exact]
  rfl

private abbrev view (s : Cpu) : Regs × Val × Mem × Option MsErr := (s.regs, s.rip, s.mem, s.ms)

private theorem bin_view (s : Cpu) (k : BinKind) (dst src : GPR)
    (known : k = .xor ∨ k = .and) (live : s.ms = none) :
    view (step ⟨.bin k .q (.reg dst) (.reg src), 3⟩ s) =
      (s.regs.set dst (if k = .xor then s.regs.get dst ^^^ s.regs.get src else
        s.regs.get dst &&& s.regs.get src), s.rip + 3#64, s.mem, none) := by
  rcases known with rfl | rfl <;>
    simp [view, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Operand.locked, Op.lockIllegal,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip,
      Value.writeView_q, q_trunc]

theorem mask_core_effect (s : Cpu) (live : s.ms = none) :
    let a := s.regs.get .rdx
    let b := s.regs.get .rcx
    let v := (b ^^^ a) &&& s.regs.get .rax
    view (execute maskCore s) =
      (((s.regs.set .rcx (b ^^^ a)).set .rcx v).set .rdx (a ^^^ v),
        s.rip + 9#64, s.mem, none) := by
  let a := s.regs.get .rdx
  let b := s.regs.get .rcx
  let v := (b ^^^ a) &&& s.regs.get .rax
  let first := step ⟨.bin .xor .q (.reg .rcx) (.reg .rdx), 3⟩ s
  let second := step ⟨.bin .and .q (.reg .rcx) (.reg .rax), 3⟩ first
  have x := bin_view s .xor .rcx .rdx (Or.inl rfl) live
  have y := bin_view first .and .rcx .rax (Or.inr rfl) (congrArg (fun t => t.2.2.2) x)
  have y' : view second = ((s.regs.set .rcx (b ^^^ a)).set .rcx v,
      s.rip + 6#64, s.mem, none) := by
    rw [show view second = _ from y]
    simp (config := {decide := true}) only [show first.regs = _ from congrArg Prod.fst x,
      show first.rip = _ from congrArg (fun t => t.2.1) x,
      show first.mem = _ from congrArg (fun t => t.2.2.1) x,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, if_neg (by decide : BinKind.and ≠ .xor)]
    rfl
  have z := bin_view second .xor .rdx .rcx (Or.inl rfl) (congrArg (fun t => t.2.2.2) y')
  change view (step ⟨.bin .xor .q (.reg .rdx) (.reg .rcx), 3⟩ second) = _
  rw [z]
  simp (config := {decide := true}) only [show second.regs = _ from congrArg Prod.fst y',
    show second.rip = _ from congrArg (fun t => t.2.1) y',
    show second.mem = _ from congrArg (fun t => t.2.2.1) y',
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, if_pos rfl]
  rfl

theorem mask_core_selected (s : Cpu) (bit : Bool) (live : s.ms = none)
    (mask : s.regs.get .rax = if bit then -1#64 else 0#64) :
    (execute maskCore s).regs.get .rdx = if bit then s.regs.get .rcx else s.regs.get .rdx := by
  have h := congrArg Prod.fst (mask_core_effect s live)
  change (execute maskCore s).regs = _ at h
  rw [h]
  simp only [Regs.get_set_same, mask]
  rw [BitVec.xor_comm (s.regs.get .rcx) (s.regs.get .rdx)]
  exact masked_word _ _ bit

#print axioms mask_core_effect
#print axioms mask_core_selected
end Crypto.BlsG1Mul.Standard.X86_64.ADX
