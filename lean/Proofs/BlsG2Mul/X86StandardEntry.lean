import Proofs.BlsG2Mul.X86StandardBlocks

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)

def enterPointers : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rdx), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩]

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

theorem pointers_image : span 7 3 = enterPointers := by decide +kernel

private def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩

private theorem move_effect (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (move dst src) s =
      {s with regs := s.regs.set dst (s.regs.get src), rip := s.rip + 3#64} := by
  simp [move, Crypto.Poly1305.X86_64.step_mov, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView]

theorem pointers_effect (s : Cpu) (live : s.ms = none) :
    let t := execute enterPointers s
    t.regs.get .rbx = s.regs.get .rdx ∧
    t.regs.get .rbp = s.regs.get .rdi ∧
    t.regs.get .r13 = s.regs.get .rsi ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.mem = s.mem ∧ t.rip = s.rip + 9#64 ∧ t.ms = none := by
  let first : Cpu := {s with regs := s.regs.set .rbx (s.regs.get .rdx), rip := s.rip + 3#64}
  let second : Cpu := {first with regs := first.regs.set .rbp (first.regs.get .rdi), rip := first.rip + 3#64}
  have exact : enterPointers = [move .rbx .rdx, move .rbp .rdi, move .r13 .rsi] := rfl
  simp only [exact, execute, List.foldl_cons, List.foldl_nil, move_effect _ _ _ live]
  change (step (move .r13 .rsi) (step (move .rbp .rdi) first)).regs.get .rbx = _ ∧ _
  rw [move_effect first _ _ (show first.ms = none from live)]
  change (step (move .r13 .rsi) second).regs.get .rbx = _ ∧ _
  rw [move_effect second _ _ (show second.ms = none from live)]
  simp (config := {decide := true}) [second, first, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, live]

#print axioms pointers_image
#print axioms pointers_effect
end Crypto.BlsG2Mul.Standard.X86_64
