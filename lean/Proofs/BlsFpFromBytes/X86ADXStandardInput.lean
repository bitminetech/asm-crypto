import Proofs.BlsFpFromBytes.X86ADXStandardCode
import Proofs.KzgFrFromDigest.X86Entry

namespace Crypto.BlsFpFromBytes.StandardADXX86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (saveWord save_word_effect)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Kzg.FrFromDigest (reverse_load_word)
open Crypto.Kzg.FrFromDigest.X86_64 (reverse_effect)

def loadOperand (source loadWidth : Nat) : Instr :=
  ⟨.mov .q (.reg .rax) (.mem (fromReg .rdi (BitVec.ofNat 64 source))), loadWidth⟩

theorem load_effect (s : Cpu) (source loadWidth : Nat) (live : s.ms = none) :
    step (loadOperand source loadWidth) s = {s with
      regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 source))
      rip := s.rip + BitVec.ofNat 64 loadWidth} := by
  rw [loadOperand, step_mov_reg_mem _ _ _ live rfl]
  simp [Cpu.setReg, Cpu.getReg, Value.writeView, Ea.addr, Ea.offset, fromReg]

def stagedWord (s : Cpu) (source target loadWidth storeWidth : Nat) : Cpu :=
  let v := Crypto.Kzg.FrFromDigest.decodeWord (byteView s.mem) (s.regs.get .rdi + BitVec.ofNat 64 source)
  { s with mem := s.mem.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 target) v
           regs := s.regs.set .rax v
           rip := s.rip + BitVec.ofNat 64 (loadWidth + 3 + storeWidth) }

set_option maxRecDepth 16000 in
theorem word_effect (s : Cpu) (source target loadWidth storeWidth : Nat) (live : s.ms = none) :
    execute (decodeWord source target loadWidth storeWidth) s = stagedWord s source target loadWidth storeWidth := by
  change execute [loadOperand source loadWidth, ⟨.bswap .q .rax, 3⟩,
    saveWord .rsp (BitVec.ofNat 64 target) .rax storeWidth] s = _
  simp only [execute, List.foldl_cons, List.foldl_nil, load_effect _ _ _ live,
    reverse_effect, save_word_effect, live, Regs.get_set_same,
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]

  simp only [stagedWord, live, ← reverse_load_word, byteView_read64, BitVec.ofNat_add, BitVec.add_assoc]
  congr 1


theorem staged_live (s : Cpu) (a b c d : Nat) : (stagedWord s a b c d).ms = s.ms := rfl

end Crypto.BlsFpFromBytes.StandardADXX86_64
