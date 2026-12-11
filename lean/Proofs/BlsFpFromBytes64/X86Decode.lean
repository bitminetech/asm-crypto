import Proofs.BlsFpFromBytes64.X86Code
import Proofs.KzgFrFromDigest.X86Entry

namespace Crypto.BlsFpFromBytes64.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append saveWord save_word_effect)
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


def stagedLimb (s : Cpu) (index : Nat) : Cpu :=
  let source := 56 - 8 * index
  stagedWord s source (8 * index) (if source = 0 then 3 else 4) (if index = 0 then 4 else 5)

theorem load_limb_effect (s : Cpu) (index : Nat) (live : s.ms = none) :
    execute (loadLimb index) s = stagedLimb s index := by
  let source := 56 - 8 * index
  change execute [loadOperand source (if source = 0 then 3 else 4), ⟨.bswap .q .rax, 3⟩,
    saveWord .rsp (BitVec.ofNat 64 (8 * index)) .rax (if index = 0 then 4 else 5)] s = _
  simp only [execute, List.foldl_cons, List.foldl_nil, load_effect _ _ _ live,
    reverse_effect, save_word_effect, live, Regs.get_set_same,
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
  simp only [stagedLimb, stagedWord, live, ← reverse_load_word, byteView_read64, BitVec.ofNat_add, BitVec.add_assoc]
  congr 1

theorem staged_limb_live (s : Cpu) (index : Nat) : (stagedLimb s index).ms = s.ms := rfl

theorem staged_limb_stack (s : Cpu) (index : Nat) :
    (stagedLimb s index).regs.get .rsp = s.regs.get .rsp := by
  simp [stagedLimb, stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]

theorem staged_limb_source (s : Cpu) (index : Nat) :
    (stagedLimb s index).regs.get .rdi = s.regs.get .rdi := by
  simp [stagedLimb, stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdi)]

theorem staged_limb_destination (s : Cpu) (index : Nat) :
    (stagedLimb s index).regs.get .rbx = s.regs.get .rbx := by
  simp [stagedLimb, stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbx)]

theorem staged_limbs_effect (s : Cpu) (indices : List Nat) (live : s.ms = none) :
    execute (indices.flatMap loadLimb) s = indices.foldl stagedLimb s := by
  induction indices generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [List.flatMap_cons, execute_append, load_limb_effect _ _ live]
    exact ih _ ((staged_limb_live s i).trans live)

end Crypto.BlsFpFromBytes64.X86_64
