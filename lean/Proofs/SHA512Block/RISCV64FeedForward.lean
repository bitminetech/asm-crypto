import Models.SHA512BlocksImage
import Proofs.SHA512Block.RISCV64RoundGroup
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction Reg Width)
open Crypto.Poly1305.RISCV64 (Op execute execute_append decodeChunk)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word writeWords_outside)
open Crypto.Reference.SHA512Block (Word)

def workingReg (i : Nat) : Reg :=
  match i with
  | 0 => 8
  | 1 => 9
  | _ => BitVec.ofNat 5 (16 + i)

def digestPointer (s : CPU) : Addr := s.reg 10#5

def feedWord (i : Nat) : List Op :=
  let off := BitVec.ofNat 64 (8 * i)
  [scalar (.load .double 5 10 off) 4, scalar (.add 5 5 (workingReg i)) 2,
    scalar (.store .double 5 10 off) 4]

def feedWords : Nat → List Op
  | 0 => []
  | n + 1 => feedWords n ++ feedWord n

def feedForwardImage := (Crypto.SHA512Blocks.Image.RISCV64.drop 394).take 24

set_option maxRecDepth 8192 in
theorem feedForward_decodes :
    feedForwardImage.mapM decodeChunk =
      some (feedWords 8) := by decide +kernel

def sumWord (s : CPU) (i : Nat) : Word :=
  s.mem.read64 (digestPointer s + BitVec.ofNat 64 (8 * i)) + s.reg (workingReg i)

set_option maxRecDepth 4096 in
private theorem feedWord_shape (s : CPU) (i : Nat) (apart : workingReg i ≠ 5) :
    execute (feedWord i) s =
      let value := sumWord s i
      let next := (s.advance 10).put 5 value
      next.write (s.mem.write64 (digestPointer s + BitVec.ofNat 64 (8 * i)) value) := by
  let off := BitVec.ofNat 64 (8 * i)
  let loaded := (s.advance 4).put 5 (s.mem.read64 (digestPointer s + off))
  let mixed := (loaded.advance 2).put 5 (sumWord s i)
  have read : loaded.reg (workingReg i) = s.reg (workingReg i) := by
    dsimp only [loaded]
    rw [Crypto.RISCV64.reg_put, if_neg apart, Crypto.RISCV64.reg_advance]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · rfl
  have afterAdd : (scalar (.add 5 5 (workingReg i)) 2).step loaded = mixed := by
    change (loaded.advance 2).put 5 (loaded.reg 5 + loaded.reg (workingReg i)) = _
    rw [read]
    simp (config := {decide := true}) [loaded, mixed, sumWord, off]
  have merged : mixed = (s.advance 6).put 5 (sumWord s i) := by
    simp [mixed, loaded, CPU.advance, CPU.put, BitVec.add_assoc, Vector.set_set]
  change (scalar (.store .double 5 10 off) 4).step
    ((scalar (.add 5 5 (workingReg i)) 2).step loaded) = _
  rw [afterAdd, merged]
  simp (config := {decide := true}) [scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.store, CPU.advance,
    CPU.write, CPU.reg, CPU.put, digestPointer, off, BitVec.add_assoc]

private theorem workReg_safe (i : Nat) (hi : i < 8) : workingReg i ≠ 5 ∧ workingReg i ≠ 5#5 := by
  interval_cases i <;> decide

structure FeedProgress (s out : CPU) (n : Nat) : Prop where
  memory : out.mem = writeWords s.mem (digestPointer s) (sumWord s) n
  registers : ∀ r, r ≠ 5#5 → out.reg r = s.reg r

set_option maxRecDepth 8192 in
theorem feedWords_effect (s : CPU) (n : Nat) (bound : n ≤ 8) : FeedProgress s (execute (feedWords n) s) n := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ n ih =>
    rw [feedWords, execute_append]
    let before := execute (feedWords n) s
    have prior := ih (by omega)
    have regs := workReg_safe n (by omega)
    have dst : digestPointer before = digestPointer s := prior.registers _ (by decide)
    have original : before.mem.read64 (digestPointer s + BitVec.ofNat 64 (8 * n)) =
        s.mem.read64 (digestPointer s + BitVec.ofNat 64 (8 * n)) := by
      rw [prior.memory]
      apply read64_eq_of_cells
      intro j
      apply writeWords_outside
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Crypto.ARM64.Imported.address_delta,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      omega
    have saved : before.reg (workingReg n) = s.reg (workingReg n) := prior.registers _ regs.2
    have memory : before.mem = writeWords s.mem (digestPointer s) (sumWord s) n := prior.memory
    have word : sumWord before n = sumWord s n := by
      simp only [sumWord, dst, original, saved]
    rw [feedWord_shape before n regs.1]
    refine ⟨?_, ?_⟩
    · simp only [Crypto.RISCV64.memory_write, word, dst, memory, writeWords]
    · intro r kept
      rw [Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
      by_cases zero : r = 0
      · subst r; simp (config := {decide := true}) [show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]
      · have five : r ≠ 5 := kept
        rw [if_neg zero, if_neg five]
        exact prior.registers r kept

end Crypto.SHA512Block.RISCV64
