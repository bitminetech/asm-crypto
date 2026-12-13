import Proofs.Poly1305.RISCV64BlockMultiply
import Proofs.Poly1305.RISCV64Replay
import Proofs.Keccak256.WordFrame

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr Reg CPU)
open Crypto.ARM64.Imported (address_delta)

def blocksEnter : List Op :=
  [scalar (.addi 2#5 2#5 (-32#64)) 2, scalar (.load .double 13#5 12#5 8#64) 2,
   scalar (.load .double 12#5 12#5 0#64) 2, scalar (.store .double 13#5 2#5 16#64) 2,
   scalar (.load .double 13#5 10#5 0#64) 2, scalar (.load .double 14#5 10#5 8#64) 2,
   scalar (.load .double 15#5 10#5 16#64) 2, scalar (.load .double 16#5 10#5 24#64) 4,
   scalar (.load .double 17#5 10#5 32#64) 4, scalar (.load .double 5#5 10#5 40#64) 4]

def blocksGuard : List Op :=
  [scalar (.branch .eq 12#5 0#5 190#64) 2, scalar (.addi 6#5 0#5 16#64) 2,
   scalar (.branch .geu 12#5 6#5 36#64) 4]

def clearTail : List Op := [scalar (.store .double 0#5 2#5 0#64) 2, scalar (.store .double 0#5 2#5 8#64) 2,
  scalar (.addi 6#5 0#5 0#64) 2]

def copyTailByte : List Op :=
  [scalar (.add 7#5 11#5 6#5) 4, scalar (.load .byte 7#5 7#5 0#64) 4,
   scalar (.add 28#5 2#5 6#5) 4, scalar (.store .byte 7#5 28#5 0#64) 4,
   scalar (.addi 6#5 6#5 1#64) 2, scalar (.branch .ltu 6#5 12#5 (-18#64)) 4]

def selectTail : List Op := [scalar (.add 11#5 0#5 2#5) 2, scalar (.addi 12#5 0#5 16#64) 2]

def blockInput : List Op :=
  [scalar (.load .double 6#5 11#5 0#64) 4, scalar (.load .double 7#5 11#5 8#64) 4,
   scalar (.addi 11#5 11#5 16#64) 2, scalar (.addi 12#5 12#5 (-16#64)) 2]

def repeatBlocks : Op := scalar (.jump (-188#64)) 2

def blocksFinish : List Op :=
  [scalar (.store .double 13#5 10#5 0#64) 2, scalar (.store .double 14#5 10#5 8#64) 2,
   scalar (.store .double 15#5 10#5 16#64) 2, scalar (.addi 10#5 0#5 0#64) 2,
   scalar (.addi 2#5 2#5 32#64) 2, scalar .ret 2]

def blocksProgram : List Op :=
  blocksEnter ++ blocksGuard ++ clearTail ++ copyTailByte ++ selectTail ++ blockInput ++
    blockAdd ++ blockMultiply ++ blockFold ++ [repeatBlocks] ++ blocksFinish

set_option maxRecDepth 8192 in
theorem blocks_program_decoded : blocksInstructions.mapM decodeChunk = some blocksProgram := by decide +kernel

def stackFloor (s : CPU) : Word := s.reg 2#5 - 32#64
def remaining (s : CPU) : Nat := (s.reg 12#5).toNat
def blocksCountWord (s : CPU) : Word := s.mem.read64 (s.reg 12#5)
def blocksPadWord (s : CPU) : Word := s.mem.read64 (s.reg 12#5 + 8#64)
def blocksInputCount (s : CPU) : Nat := (blocksCountWord s).toNat
def limb (s : CPU) (i : Nat) : Word := s.mem.read64 (s.reg 10#5 + BitVec.ofNat 64 (8 * i))
def blockAccumulator (s : CPU) : Nat := accValue (s.reg 13#5) (s.reg 14#5) (s.reg 15#5)

private theorem zeroReg (s : CPU) : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s

macro "eval_scalar" : tactic => `(tactic|
  simp (config := {decide := true}) [execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.Width.store, Crypto.RISCV64.Branch.taken, zeroReg, BitVec.ult_eq_decide,
    BitVec.add_assoc, BitVec.sub_eq_add_neg])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5300000 in
theorem enter_blocks (s : CPU) (apart : ∀ i < 6, ∀ a b : Fin 8,
      s.reg 10#5 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 a.val ≠
        stackFloor s + 16#64 + BitVec.ofNat 64 b.val) :
    let out := execute blocksEnter s
    out.reg 13#5 = limb s 0 ∧ out.reg 14#5 = limb s 1 ∧ out.reg 15#5 = limb s 2 ∧
    out.reg 16#5 = limb s 3 ∧ out.reg 17#5 = limb s 4 ∧ out.reg 5#5 = limb s 5 ∧
    out.reg 10#5 = s.reg 10#5 ∧ out.reg 11#5 = s.reg 11#5 ∧ out.reg 12#5 = blocksCountWord s ∧
    out.reg 2#5 = stackFloor s ∧ out.reg 1#5 = s.reg 1#5 ∧ out.pc = s.pc + 26#64 ∧
    out.mem = s.mem.write64 (stackFloor s + 16#64) (blocksPadWord s) := by
  have readState (i : Nat) (hi : i < 6) :
      (s.mem.write64 (stackFloor s + 16#64) (blocksPadWord s)).read64
        (s.reg 10#5 + BitVec.ofNat 64 (8 * i)) = limb s i :=
    Crypto.Keccak256.readWord_write_outside _ _ _ _ (apart i hi)
  have w0 := readState 0 (by decide)
  have w1 := readState 1 (by decide)
  have w2 := readState 2 (by decide)
  have w3 := readState 3 (by decide)
  have w4 := readState 4 (by decide)
  have w5 := readState 5 (by decide)
  simp only [stackFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul, BitVec.add_zero] at w0 w1 w2 w3 w4 w5
  simp only [blocksEnter, stackFloor]
  simp (config := {decide := true}) [execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.Width.store, BitVec.add_assoc, BitVec.sub_eq_add_neg, blocksCountWord, blocksPadWord]
  exact ⟨w0, w1, w2, w3, w4, w5⟩

theorem zero_guard (s : CPU) :
    execute (blocksGuard.take 1) s =
      if s.reg 12#5 = 0#64 then {s with pc := s.pc + 190#64} else s.advance 2 := by
  simp only [blocksGuard, List.take_succ_cons, List.take_zero]
  eval_scalar

theorem full_guard (s : CPU) :
    let out := execute (blocksGuard.drop 1) s
    out.pc = s.pc + (if 16 ≤ remaining s then 38#64 else 6#64) ∧
    out.mem = s.mem ∧ ∀ r, r ≠ 6#5 → out.reg r = s.reg r := by
  simp only [blocksGuard, List.drop_succ_cons, List.drop_zero, remaining]
  eval_scalar
  split <;> simp_all [BitVec.add_assoc, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write]
  all_goals
    intro r other
    have index : r.toNat ≠ 6 := fun eq => other (BitVec.eq_of_toNat_eq eq)
    simp [Vector.getElem_set, Ne.symm index]


def paddedTail (s : CPU) : Arm64.Memory := (s.mem.write64 (s.reg 2#5) 0#64).write64 (s.reg 2#5 + 8#64) 0#64

theorem clear_tail (s : CPU) :
    let out := execute clearTail s
    out.pc = s.pc + 6#64 ∧ out.mem = paddedTail s ∧ out.reg 6#5 = 0#64 ∧
      ∀ r, r ≠ 6#5 → out.reg r = s.reg r := by
  simp only [clearTail, paddedTail]
  eval_scalar
  intro r h
  by_cases zero : r = 0#5 <;> simp [zero, h, zeroReg]

theorem copy_tail_byte (s : CPU) :
    let i := s.reg 6#5
    let out := execute copyTailByte s
    out.mem = s.mem.write8 (s.reg 2#5 + i) (s.mem.read8 (s.reg 11#5 + i)) ∧
      out.reg 6#5 = i + 1#64 ∧
      out.pc = (if (i + 1#64).toNat < remaining s then s.pc else s.pc + 22#64) ∧
      ∀ r, r ≠ 6#5 → r ≠ 7#5 → r ≠ 28#5 → out.reg r = s.reg r := by
  simp only [copyTailByte, remaining]
  eval_scalar
  split <;> simp_all [BitVec.add_assoc, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write]
  all_goals
    intro r nr6 nr7 nr28
    have a6 : r.toNat ≠ 6 := fun eq => nr6 (BitVec.eq_of_toNat_eq eq)
    have a7 : r.toNat ≠ 7 := fun eq => nr7 (BitVec.eq_of_toNat_eq eq)
    have a28 : r.toNat ≠ 28 := fun eq => nr28 (BitVec.eq_of_toNat_eq eq)
    simp [Vector.getElem_set, Ne.symm a6, Ne.symm a7, Ne.symm a28]


theorem select_tail (s : CPU) :
    let out := execute selectTail s
    out.mem = s.mem ∧ out.pc = s.pc + 4#64 ∧ out.reg 11#5 = s.reg 2#5 ∧ out.reg 12#5 = 16#64 ∧
      ∀ r, r ≠ 11#5 → r ≠ 12#5 → out.reg r = s.reg r := by
  simp only [selectTail]
  eval_scalar
  intro r h1 h2
  by_cases zero : r = 0#5 <;> simp [zero, h1, h2, zeroReg]

theorem block_input (s : CPU) :
    let p := s.reg 11#5
    let out := execute blockInput s
    out.pc = s.pc + 12#64 ∧ out.mem = s.mem ∧ out.reg 6#5 = s.mem.read64 p ∧ out.reg 7#5 = s.mem.read64 (p + 8#64) ∧
      out.reg 11#5 = p + 16#64 ∧ out.reg 12#5 = s.reg 12#5 - 16#64 ∧
      ∀ r, r ≠ 6#5 → r ≠ 7#5 → r ≠ 11#5 → r ≠ 12#5 → out.reg r = s.reg r := by
  simp only [blockInput]
  eval_scalar
  intro r h1 h2 h3 h4
  by_cases zero : r = 0#5 <;> simp [zero, h1, h2, h3, h4, zeroReg]

theorem finish_blocks (s : CPU) :
    let p := s.reg 10#5
    let out := execute blocksFinish s
    out.mem = ((s.mem.write64 p (s.reg 13#5)).write64 (p + 8#64) (s.reg 14#5)).write64 (p + 16#64) (s.reg 15#5) ∧
      out.reg 2#5 = s.reg 2#5 + 32#64 ∧ out.pc = s.reg 1#5 &&& ~~~(1#64) ∧
      out.reg 10#5 = 0#64 := by
  simp only [blocksFinish]
  eval_scalar
  simp (config := {decide := true}) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write]

end Crypto.Poly1305.RISCV64
