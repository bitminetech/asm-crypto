import Proofs.AES128CTR.RISCV64ExpandWord
import Proofs.AES128CTR.RISCV64EncryptTranspose

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (read32_write32 write32_cells_outside)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def subWordBuffer (s : CPU) : BitVec 64 := s.reg 2#5 + 176#64

def clearSubWord : List Op := (List.range 8).map fun i =>
  scalar (.store .double 0 2 (BitVec.ofNat 64 (176 + 8 * i))) 2

def storeSubWord : Op := scalar (.store .word 21 2 176) 2

def subWordArgument : Op := scalar (.addi 10 2 176) 2

def subWordArguments (inverse : Bool) : List Op :=
  [subWordArgument] ++ bitsliceDirectionArgument (if inverse then 0x20e#64 else 0x21a#64)

def subWordBitsliceCall (inverse : Bool) : Op := aesCall (if inverse then 0x336#64 else 0x34a#64)
def subWordSboxCall : Op := aesCall 0x7c4#64

set_option maxRecDepth 8192 in
theorem expand_subword_code_bound :
    ((expandInstructions.drop 33).take 19).mapM decodeChunk = some
      (clearSubWord ++ [storeSubWord] ++ subWordArguments false ++ [subWordBitsliceCall false] ++
       [subWordArgument, subWordSboxCall] ++ subWordArguments true ++ [subWordBitsliceCall true]) := by
  decide +kernel

@[local simp] private theorem advance_registers (s : CPU) (n : Nat) : (s.advance n).regs = s.regs := rfl

@[local simp] private theorem write_registers (s : CPU) (m : Crypto.RISCV64.Memory) : (s.write m).regs = s.regs := rfl

theorem clear_subword_effect (s : CPU) :
    let out := runDecoded clearSubWord s
    out.regs = s.regs ∧ out.pc = s.pc + 16#64 ∧
    out.mem = writeWords s.mem (subWordBuffer s) (fun _ => 0#64) 8 := by
  have bytes : (s.reg 2#5 + 176#64) + 0#64 = s.reg 2#5 + 176#64 := BitVec.add_zero _
  simp (config := {decide := true}) [clearSubWord, subWordBuffer, runDecoded, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store,
    List.range_succ, writeWords, BitVec.add_assoc, bytes,
    show s.reg 0#5 = 0#64 from rfl]

theorem store_subword_effect (s : CPU) :
    storeSubWord.step s = (s.advance 2).write (s.mem.write32 (subWordBuffer s) ((s.reg 21#5).setWidth 32)) := rfl

def subWordPrepare (s : CPU) : CPU := storeSubWord.step (runDecoded clearSubWord (runDecoded expandRotateWord s))

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
theorem subword_prepare_effect (base : BitVec 64) (s : CPU) (w : BitVec 32)
    (word : s.reg 21#5 = w.zeroExtend 64) (pc : s.pc = expandPC base 0x48) :
    let out := subWordPrepare s
    out.mem.read32 (subWordBuffer s) = w.rotateRight 8 ∧
    (∀ r : Reg, r ≠ 6#5 → r ≠ 7#5 → r ≠ 21#5 → out.reg r = s.reg r) ∧
    out.pc = expandPC base 0x6c ∧
    (∀ p, 64 ≤ (p - subWordBuffer s).toNat → out.mem.cells p = s.mem.cells p) := by
  let rotated := runDecoded expandRotateWord s
  let cleared := runDecoded clearSubWord rotated
  obtain ⟨value, mem, cursor, kept⟩ := expand_rotate_word_effect s w word
  obtain ⟨registers, clearPC, clearMem⟩ := clear_subword_effect rotated
  have clearReg (r : Reg) : cleared.reg r = rotated.reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [show cleared.regs = _ from registers]
  have address : subWordBuffer rotated = subWordBuffer s := congrArg (· + 176#64) (kept _ (by decide) (by decide) (by decide))
  have clearedAddress : subWordBuffer cleared = subWordBuffer s :=
    (congrArg (· + 176#64) (clearReg 2#5)).trans address
  have written : (subWordPrepare s).mem =
      (writeWords s.mem (subWordBuffer s) (fun _ => 0#64) 8).write32 (subWordBuffer s) (w.rotateRight 8) := by
    unfold subWordPrepare
    change (storeSubWord.step cleared).mem = _
    rw [store_subword_effect, Crypto.RISCV64.memory_write, show cleared.mem = _ from clearMem, show rotated.mem = _ from mem,
      clearedAddress, address, clearReg, show rotated.reg 21#5 = _ from value]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [written, read32_write32]
  · intro r a b c
    change (storeSubWord.step cleared).reg r = _
    rw [store_subword_effect, Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_advance, clearReg]
    exact kept _ a b c
  · change (storeSubWord.step cleared).pc = _
    rw [store_subword_effect, Crypto.RISCV64.pc_write, Crypto.RISCV64.pc_advance,
      show cleared.pc = _ from clearPC, show rotated.pc = _ from cursor, pc,
      expand_pc_plus, expand_pc_plus, expand_pc_plus]
  · intro p away
    rw [written]
    exact (write32_cells_outside _ _ _ _ (Nat.le_trans (by decide) away)).trans (writeWords_outside _ _ _ _ _ away)

end Crypto.AES128CTR.RISCV64
