import Proofs.BlsFpNeg.X86StandardSerial
import Proofs.BlsFpNeg.EthLibAdapter
import Proofs.Poly1305.X86BlockMultiply

namespace Crypto.BlsFpNeg.X86_64.Standard
open X86 Crypto.BlsFpNeg
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (step_mov)

private def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
def entryMoves : List Instr :=
  [move .rax .rdi, move .rdi .rsi, move .rsi .rax]

theorem prefix_decodes :
    (Crypto.BlsFpNeg.StandardImage.x86Instructions.take 3).mapM decodeChunk = some entryMoves := by
  decide +kernel

theorem prefix_effect (s : Cpu) (live : s.ms = none) :
    let out := execute entryMoves s
    out.regs.get .rdi = s.regs.get .rsi ∧ out.regs.get .rsi = s.regs.get .rdi ∧
    out.regs.get .rsp = s.regs.get .rsp ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = s.rip + 9#64 := by
  simp (config := {decide := true}) [entryMoves, move, execute, step_mov, live, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem entry_body_serial (s : Cpu) (live : s.ms = none)
    (constant : memoryWords s (s.rip + BitVec.ofNat 64
      Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) = modulusWords)
    (valid : (memoryWords s (s.regs.get .rdi)).value < modulus) :
    let out := execute body (execute entryMoves s)
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rsi)
      (negateWords (memoryWords s (s.regs.get .rdi))) ∧ out.ms = none ∧
      Result (memoryWords s (s.regs.get .rdi)).bytes
        (negateWords (memoryWords s (s.regs.get .rdi))).bytes := by
  obtain ⟨dst, src, sp, mem, active, pc⟩ := prefix_effect s live
  have values (p : Val) : memoryWords (execute entryMoves s) p = memoryWords s p := by
    simp [memoryWords, mem]
  have constants : memoryWords (execute entryMoves s)
      ((execute entryMoves s).rip + BitVec.ofNat 64 x86ModulusOffset) = modulusWords := by
    rw [values, pc]
    simpa [x86ModulusOffset, Crypto.BlsFpNeg.StandardImage.x86ModulusOffset, BitVec.add_assoc] using constant
  have bounded : (memoryWords (execute entryMoves s)
      ((execute entryMoves s).regs.get .rsi)).value < modulus := by
    rw [src, values]
    exact valid
  have result := body_serial (execute entryMoves s) active constants bounded
  dsimp only at result ⊢
  rw [dst, src, values, mem] at result
  exact result

theorem entry_body_ethlib (s : Cpu) (live : s.ms = none)
    (constant : memoryWords s (s.rip + BitVec.ofNat 64
      Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) = modulusWords)
    (valid : (memoryWords s (s.regs.get .rdi)).value < modulus) :
    let a := memoryWords s (s.regs.get .rdi)
    let out := execute body (execute entryMoves s)
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rsi) (negateWords a) ∧
      out.ms = none ∧ (negateWords a).value = ethlibReference a.bytes := by
  obtain ⟨effect, running, _⟩ := entry_body_serial s live constant valid
  exact ⟨effect, running, negateWords_ethlib _ valid⟩

#print axioms entry_body_ethlib
#print axioms prefix_effect
#print axioms entry_body_serial
end Crypto.BlsFpNeg.X86_64.Standard
