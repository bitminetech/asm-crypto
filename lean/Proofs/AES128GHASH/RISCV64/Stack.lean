import Proofs.AES128GHASH.RISCV64.Inner

open AES128GHASH.Image

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def stackEnter : List Op :=
  [scalar (.addi 2 2 (-32#64)) 2, scalar (.store .double 8 2 16) 2, scalar (.store .double 9 2 24) 2]

def stackLeave : List Op :=
  [scalar (.load .double 8 2 16) 2, scalar (.load .double 9 2 24) 2,
    scalar (.addi 2 2 32) 2, scalar .ret 2]

theorem stack_code_decodes :
    ((riscv64.filter fun (off, _) => off < 6).map Prod.snd).mapM decodeChunk = some stackEnter ∧
    ((riscv64.filter fun (off, _) => 0x2d2 ≤ off && off < 0x2da).map Prod.snd).mapM decodeChunk =
      some stackLeave := by decide +kernel

private def stackDown (s : CPU) : CPU :=
  (s.advance 2).put 2#5 (s.reg 2#5 + -32#64)

private def spill (s : CPU) (r : Reg) (off : Addr) : CPU :=
  (s.advance 2).write (s.mem.write64 (s.reg 2#5 + off) (s.reg r))

private def reload (s : CPU) (r : Reg) (off : Addr) : CPU :=
  (s.advance 2).put r (s.mem.read64 (s.reg 2#5 + off))

private def stackUp (s : CPU) : CPU :=
  (s.advance 2).put 2#5 (s.reg 2#5 + 32#64)

private def restorePC (s : CPU) : CPU :=
  {s with pc := s.reg 1#5 &&& 0xfffffffffffffffe#64}

private theorem restorePC_reg (s : CPU) (r : Reg) : (restorePC s).reg r = s.reg r := rfl

private theorem enters_as (s : CPU) :
    runDecoded stackEnter s = spill (spill (stackDown s) 8#5 16#64) 9#5 24#64 := rfl

private theorem leaves_as (s : CPU) :
    runDecoded stackLeave s = restorePC (stackUp (reload (reload s 8#5 16#64) 9#5 24#64)) := rfl

private theorem stack_down_reg (s : CPU) :
    (stackDown s).reg 2#5 = s.reg 2#5 - 32#64 := by
  have nonzero : (2#5 : Reg) ≠ 0 := by decide
  simp only [stackDown, Crypto.RISCV64.reg_put, if_neg nonzero, if_true, BitVec.sub_eq_add_neg]

private theorem stack_down_preserved (s : CPU) (r : Reg) (other : r ≠ 2#5) :
    (stackDown s).reg r = s.reg r := by
  by_cases zero : r = 0
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · simp only [stackDown, Crypto.RISCV64.reg_put, if_neg zero, if_neg other, Crypto.RISCV64.reg_advance]

private theorem enter_sp (s : CPU) :
    (spill (spill (stackDown s) 8#5 16#64) 9#5 24#64).reg 2#5 = s.reg 2#5 - 32#64 := by
  simp only [spill, Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_advance, stack_down_reg]

private theorem enter_pc (s : CPU) :
    (spill (spill (stackDown s) 8#5 16#64) 9#5 24#64).pc = s.pc + 6#64 := by
  simp only [spill, stackDown, Crypto.RISCV64.pc_write, Crypto.RISCV64.pc_advance,
    Crypto.RISCV64.pc_put, BitVec.add_assoc]
  rfl

private theorem enter_memory (s : CPU) :
    (spill (spill (stackDown s) 8#5 16#64) 9#5 24#64).mem =
      (s.mem.write64 (s.reg 2#5 - 32#64 + 16#64) (s.reg 8#5)).write64
        (s.reg 2#5 - 32#64 + 24#64) (s.reg 9#5) := by
  have preserves8 := stack_down_preserved s 8#5 (by decide)
  have preserves9 := stack_down_preserved s 9#5 (by decide)
  have baseMem : (stackDown s).mem = s.mem := rfl
  simp only [spill, Crypto.RISCV64.memory_write, Crypto.RISCV64.reg_write,
    Crypto.RISCV64.reg_advance, baseMem, stack_down_reg, preserves8, preserves9]

theorem stack_enter_effect (s : CPU) :
    let out := runDecoded stackEnter s
    out.reg 2#5 = s.reg 2#5 - 32#64 ∧ out.pc = s.pc + 6#64 ∧
    out.mem = (s.mem.write64 (s.reg 2#5 - 32#64 + 16#64) (s.reg 8#5)).write64
      (s.reg 2#5 - 32#64 + 24#64) (s.reg 9#5) := by
  dsimp only
  rw [enters_as]
  exact ⟨enter_sp s, enter_pc s, enter_memory s⟩

theorem stack_leave_effect (s : CPU) :
    let out := runDecoded stackLeave s
    out.reg 2#5 = s.reg 2#5 + 32#64 ∧ out.pc = s.reg 1#5 &&& 0xfffffffffffffffe#64 ∧ out.mem = s.mem ∧
    out.reg 8#5 = s.mem.read64 (s.reg 2#5 + 16#64) ∧
    out.reg 9#5 = s.mem.read64 (s.reg 2#5 + 24#64) := by
  dsimp only
  rw [leaves_as]
  have pc : ∀ t : CPU, (restorePC t).pc = t.reg 1#5 &&& 0xfffffffffffffffe#64 := fun _ => rfl
  have mem : ∀ t : CPU, (restorePC t).mem = t.mem := fun _ => rfl
  simp (config := {decide := true}) only [restorePC_reg, pc, mem, stackUp, reload,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, and_self, if_true, if_false, eq_self, true_and]

#print axioms stack_code_decodes
end AES128GHASH.RV64
