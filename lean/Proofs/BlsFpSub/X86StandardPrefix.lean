import Models.BlsFpSubStandardImage
import Proofs.BlsFpSub.X86StandardCode
import Proofs.Poly1305.X86BlockMultiply

namespace Crypto.BlsFpSub.X86_64.Standard
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (step_mov)

private def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
def entryMoves : List Instr :=
  [move .rax .rdi, move .rdi .rdx, move .rdx .rsi, move .rsi .rax]

theorem prefix_decodes : (Crypto.BlsFpSub.StandardImage.x86Instructions.take 4).mapM decode = some entryMoves := by
  decide +kernel

theorem prefix_effect (s : Cpu) (live : s.ms = none) :
    let out := execute entryMoves s
    out.regs.get .rdi = s.regs.get .rdx ∧ out.regs.get .rsi = s.regs.get .rdi ∧
    out.regs.get .rdx = s.regs.get .rsi ∧ out.regs.get .rsp = s.regs.get .rsp ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 12#64 := by
  simp (config := {decide := true}) [entryMoves, move, execute, step_mov, live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

#print axioms prefix_effect
end Crypto.BlsFpSub.X86_64.Standard
