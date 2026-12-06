import Proofs.AES128GCMAE.RISCVFrame
import Proofs.AES128CTR.RISCV64CtrXorLeaf

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk runDecoded)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)

def wrapperPC (base : BitVec 64) (offset : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 offset

def wrapperInputCount (s : CPU) : BitVec 64 := s.mem.read64 (s.reg 12#5 + 16#64)
def wrapperOutputCapacity (s : CPU) : BitVec 64 := s.mem.read64 (s.reg 14#5)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op width)

def wrapperReadCode : List Op :=
  [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2, scalar (.add 19 0 12) 2, scalar (.add 20 0 13) 2, scalar (.add 21 0 14) 2,
    scalar (.addi 10 0 1) 2, scalar (.load .double 22 19 16) 4,
    scalar (.load .double 5 21 0) 4, scalar (.addi 6 0 40) 4]

def wrapperEnter (s : CPU) : CPU := Crypto.Poly1305.RISCV64.execute wrapperEnterCode s
def wrapperRead (s : CPU) : CPU := runDecoded wrapperReadCode (wrapperEnter s)
def wrapperGuard (s : CPU) : CPU := runGuard (wrapperRead s)

theorem wrapper_read_code_bound :
    ((instructions.drop 14).take 9).mapM decodeChunk = some wrapperReadCode := by
  decide +kernel

theorem wrapper_pc_plus (base : BitVec 64) (offset bytes : Nat) :
    wrapperPC base offset + BitVec.ofNat 64 bytes = wrapperPC base (offset + bytes) := by
  rw [wrapperPC, wrapperPC, BitVec.add_assoc, ← BitVec.ofNat_add]

set_option maxRecDepth 8192 in
private theorem wrapper_read_code_effect (s : CPU) :
    runDecoded wrapperReadCode s = (((((((((s.advance 24).put 9#5 (s.reg 10#5)).put 18#5 (s.reg 11#5)).put
      19#5 (s.reg 12#5)).put 20#5 (s.reg 13#5)).put 21#5 (s.reg 14#5)).put 10#5 1#64).put 22#5 (wrapperInputCount s)).put
        5#5 (wrapperOutputCapacity s)).put 6#5 40#64 := by
  simp (config := {decide := true}) [wrapperReadCode, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.Width.load, wrapperInputCount, wrapperOutputCapacity]
  simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc, show s.reg 0#5 = 0#64 from rfl]

structure WrapperHeaderRead (s : CPU) : Prop where
  count : ∀ j : Fin 8, 104 ≤ (s.reg 12#5 + 16#64 + BitVec.ofNat 64 j.val - savedBase s).toNat
  capacity : ∀ j : Fin 8, 104 ≤ (s.reg 14#5 + BitVec.ofNat 64 j.val - savedBase s).toNat

structure WrapperEntryResult (s out : CPU) : Prop where
  status : out.reg 10#5 = 1#64
  key : out.reg 9#5 = s.reg 10#5
  counter : out.reg 18#5 = s.reg 11#5
  input : out.reg 19#5 = s.reg 12#5
  associated : out.reg 20#5 = s.reg 13#5
  target : out.reg 21#5 = s.reg 14#5
  count : out.reg 22#5 = wrapperInputCount s
  stack : out.reg 2#5 = wrapperStack s
  memory : out.mem = wrapperSavedMemory s

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
theorem wrapper_read_effect (base : BitVec 64) (s : CPU) (pc : s.pc = wrapperPC base 0) (access : WrapperHeaderRead s) :
    WrapperEntryResult s (wrapperRead s) ∧ (wrapperRead s).reg 5#5 = wrapperOutputCapacity s ∧
    (wrapperRead s).reg 6#5 = 40#64 ∧ (wrapperRead s).pc = wrapperPC base 0x50 := by
  let opened := wrapperEnter s
  let out := wrapperRead s
  obtain ⟨regs, memory, entryPC⟩ := wrapper_enter_effect s
  have initial (r : Reg) : opened.reg r = (s.put 2#5 (wrapperStack s)).reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [show opened.regs = _ from regs]
  have count : wrapperInputCount opened = wrapperInputCount s := by
    rw [wrapperInputCount, wrapperInputCount, initial, show opened.mem = _ from memory]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_false]
    apply read64_eq_of_cells
    intro j
    exact writeWords_outside _ _ _ _ _ (access.count j)
  have cap : wrapperOutputCapacity opened = wrapperOutputCapacity s := by
    rw [wrapperOutputCapacity, wrapperOutputCapacity, initial, show opened.mem = _ from memory]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_false]
    apply read64_eq_of_cells
    intro j
    exact writeWords_outside _ _ _ _ _ (access.capacity j)
  have shape : out = _ := wrapper_read_code_effect opened
  change WrapperEntryResult s out ∧ out.reg 5#5 = _ ∧ out.reg 6#5 = _ ∧ out.pc = _
  rw [shape]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, memory⟩, ?_, ?_, ?_⟩
  all_goals simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, initial,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, count, cap, if_true, if_false]
  rw [show opened.pc = _ from entryPC, pc, wrapper_pc_plus, wrapper_pc_plus]

private theorem guard_keeps (s : CPU) (r : Reg) (keep : r ≠ 5#5) : (runGuard s).reg r = s.reg r := by
  have branch (test : Crypto.RISCV64.Branch) (lhs rhs : Reg) (d : BitVec 64) (t : CPU) :
      ((scalar (.branch test lhs rhs d) 4).step t).reg r = t.reg r := by
    change (if test.taken (t.reg lhs) (t.reg rhs) then {t with pc := t.pc + d} else t.advance 4).reg r = _
    split <;> rfl
  have sub (t : CPU) : (subtractHeader.step t).reg r = t.reg r := by
    change ((t.advance 4).put 5#5 (t.reg 5#5 - t.reg 6#5)).reg r = _
    rw [Crypto.RISCV64.reg_put, if_neg keep, Crypto.RISCV64.reg_advance]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · rfl
  dsimp only [runGuard]
  split
  · rw [show (checkCount.step (subtractHeader.step (checkCapacity.step s))).reg r = _ from branch _ _ _ _ _,
      sub, show (checkCapacity.step s).reg r = _ from branch _ _ _ _ _]
  · exact branch _ _ _ _ _

theorem wrapper_guard_effect (base : BitVec 64) (s : CPU) (pc : s.pc = wrapperPC base 0)
    (access : WrapperHeaderRead s) :
    WrapperEntryResult s (wrapperGuard s) ∧ (wrapperGuard s).pc = wrapperPC base
      (if (wrapperOutputCapacity s).toNat < 40 + (wrapperInputCount s).toNat then 0x244 else 0x5c) := by
  let entered := wrapperRead s
  let out := wrapperGuard s
  obtain ⟨state, cap, header, cursor⟩ := wrapper_read_effect base s pc access
  obtain ⟨next, mem, stack, status⟩ := guard_effect entered header
  have keep (r : Reg) (scratch : r ≠ 5#5) : out.reg r = entered.reg r := guard_keeps entered r scratch
  refine ⟨⟨status.trans state.status, (keep 9#5 (by decide)).trans state.key, (keep 18#5 (by decide)).trans state.counter,
    (keep 19#5 (by decide)).trans state.input, (keep 20#5 (by decide)).trans state.associated, (keep 21#5 (by decide)).trans state.target,
    (keep 22#5 (by decide)).trans state.count, stack.trans state.stack, mem.trans state.memory⟩, ?_⟩
  change out.pc = _
  rw [show out.pc = _ from next, show entered.reg 5#5 = _ from cap, show entered.reg 22#5 = _ from state.count,
    show entered.pc = _ from cursor, wrapper_pc_plus, wrapper_pc_plus]
  split <;> rfl

end Crypto.AES128GCMAE.RISCV64
