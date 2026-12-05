import Proofs.KzgFrInverse.X86PowerSetup
import Proofs.BlsG1Neg.CopyMemory

namespace Crypto.Kzg.FrInverse.X86_64

open X86
open Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.BlsG1Neg (copyRegion disjoint_words_unchanged)
open Crypto.HMACSHA256.ARM64 (writeWords)

def literalCopyState (s : Cpu) (offset : Val) (length : Nat) : Cpu :=
  let word := s.mem.readSize .q (s.regs.get .rcx + offset)
  {s with
    regs := s.regs.set .rax word
    mem := s.mem.writeSize .q (s.regs.get .rdx + offset) word
    rip := s.rip + BitVec.ofNat 64 (2 * length)}

theorem literal_copy_effect (s : Cpu) (offset : Val) (length : Nat) (live : s.ms = none) :
    execute (copyOneWord offset length) s = literalCopyState s offset length := by
  simp only [copyOneWord, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ live rfl]
  rw [step_mov_mem_reg _ _ _ (by exact live) rfl]
  simp [literalCopyState, Cpu.setReg, Cpu.setRip, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Ea.addr, Ea.offset,
    Value.writeView_q, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdx),
    BitVec.add_assoc, Nat.mul_comm, Nat.mul_two, BitVec.ofNat_add]

def insertedLiteral (s : Cpu) : Cpu :=
  literalCopyState (literalCopyState (literalCopyState (literalCopyState s 0 3) 8 4) 16 4) 24 4

theorem copies_one_effect (s : Cpu) (live : s.ms = none) :
    execute copyOne s = insertedLiteral s := by
  rw [copyOne, execute_append, execute_append, execute_append, literal_copy_effect s 0 3 live,
    literal_copy_effect (literalCopyState s 0 3) 8 4 live,
    literal_copy_effect (literalCopyState (literalCopyState s 0 3) 8 4) 16 4 live,
    literal_copy_effect _ 24 4 (by exact live)]
  rfl

theorem literal_copy_cursors (s : Cpu) (offset : Val) (length : Nat) :
    let t := literalCopyState s offset length
    t.regs.get .rcx = s.regs.get .rcx ∧ t.regs.get .rdx = s.regs.get .rdx ∧ t.ms = s.ms := by
  simp [literalCopyState, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rcx),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdx)]

theorem literal_copy_memory (s : Cpu) (offset : Val) (length : Nat) :
    byteView (literalCopyState s offset length).mem =
      (byteView s.mem).write64 (s.regs.get .rdx + offset)
        ((byteView s.mem).read64 (s.regs.get .rcx + offset)) := by
  simp only [literalCopyState, byteView_write64, byteView_read64]

end Crypto.Kzg.FrInverse.X86_64
