import Models.SHA512BlocksImage
import Proofs.SHA512Block.RISCV64InputWord
import Proofs.SHA512Block.RISCV64GroupFrame
import Proofs.SHA512Block.RISCV64CounterEdge

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr Memory CPU Reg Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute execute_append decodeChunk)
open EthLib.Base.ByteOrder (ofBE)

def inputWordHeader : List Op :=
  [scalar (.addi 5 0 0#64) 2, scalar (.addi 29 0 8#64) 2]

def inputWordWrite : List Op :=
  [scalar (.store .double 5 25 0#64) 4, scalar (.addi 25 25 8#64) 2]

def inputWordTail : List Op := inputWordWrite ++ countdownCode 28#5 (-0x1e#64)

def inputLoopImage := (Crypto.SHA512Blocks.Image.RISCV64.drop 18).take 12

set_option maxRecDepth 8192 in
theorem inputWord_boundaries_decode :
    (((Crypto.SHA512Blocks.Image.RISCV64.drop 18).take 2).mapM decodeChunk =
      some inputWordHeader) ∧
    (((Crypto.SHA512Blocks.Image.RISCV64.drop 26).take 4).mapM decodeChunk =
      some inputWordTail) := by decide +kernel

private theorem countdown_word (v : Nat) : BitVec.ofNat 64 (v+1) - 1#64 = BitVec.ofNat 64 v := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem counter_after_absorb (s : CPU) (n : Nat)
    (count : s.reg 29#5 = BitVec.ofNat 64 (n+1)) :
    (execute absorbByteCode s).reg 29#5 = BitVec.ofNat 64 n := by
  rw [(absorbByte_effect s).2.2.1, count, countdown_word]

attribute [local irreducible] absorbByteCode

private theorem byte_keeps (s : CPU) (n : Nat) (fit : n < 8)
    (count : s.reg 29#5 = BitVec.ofNat 64 (n+1)) (r : Reg)
    (preserves : absorbByteCode.all (preservesReg r) = true) :
    (execute byteIteration s).reg r = s.reg r := by
  rw [byteIteration, execute_append]
  change (byteBackEdge.step (execute absorbByteCode s)).reg r = s.reg r
  exact ((byteBackEdge_view _ n (counter_after_absorb s n count) fit).1 r).trans
    (run_reg_kept r absorbByteCode s preserves)

private theorem parse_keeps (s : CPU) (n : Nat) (fit : n ≤ 8)
    (count : s.reg 29#5 = BitVec.ofNat 64 n) (r : Reg)
    (preserves : absorbByteCode.all (preservesReg r) = true) :
    (runInputBytes n s).reg r = s.reg r := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have serial := byteIteration_effect s n (by omega) count
    exact (ih _ (by omega) serial.2.2.1).trans (byte_keeps s n (by omega) count r preserves)


theorem inputWordHeader_effect (s : CPU) :
    execute inputWordHeader s =
      ((s.advance 4).put 5#5 0#64).put 29#5 8#64 := by
  simp (config := {decide := true}) [inputWordHeader, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

private theorem store_effect (s : CPU) :
    execute inputWordWrite s =
      ((s.advance 6).put 25#5 (s.reg 25#5 + 8#64)).write (s.mem.write64 (s.reg 25#5) (s.reg 5#5)) := by
  simp (config := {decide := true}) [inputWordWrite, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Width.store, CPU.advance, CPU.write, CPU.put, CPU.reg, BitVec.add_assoc]

def runInputWord (s : CPU) : CPU :=
  execute inputWordTail (runInputBytes 8 (execute inputWordHeader s))

attribute [local irreducible] runInputBytes inputWordWrite countdownCode

set_option maxRecDepth 4096 in
theorem inputWord_effect (s : CPU) (n : Nat) (fit : n < 16)
    (count : s.reg 28#5 = BitVec.ofNat 64 (n + 1)) :
    let out := runInputWord s
    out.mem = s.mem.write64 (s.reg 25#5)
        (BitVec.ofNat 64 (ofBE (inputBytes s.mem (s.reg 11#5) 8))) ∧
      out.reg 11#5 = s.reg 11#5 + 8#64 ∧ out.reg 25#5 = s.reg 25#5 + 8#64 ∧
      out.reg 28#5 = BitVec.ofNat 64 n ∧
      out.pc = s.pc + (if n = 0 then 0x22#64 else 0#64) := by
  let header := execute inputWordHeader s
  let parsed := runInputBytes 8 header
  let saved := execute inputWordWrite parsed
  have head (r : Reg) (apart : r ≠ 5#5 ∧ r ≠ 29#5) : header.reg r = s.reg r := by
    change (execute inputWordHeader s).reg r = _
    rw [inputWordHeader_effect]
    by_cases z : r = 0
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp only [Crypto.RISCV64.reg_put, if_neg z, if_neg apart.1, if_neg apart.2,
        Crypto.RISCV64.reg_advance]
  have startPC : header.pc = s.pc + 4#64 := by simp [header, inputWordHeader_effect]
  have startMem : header.mem = s.mem := by simp [header, inputWordHeader_effect]
  have eight : header.reg 29#5 = 8#64 := by simp [header, inputWordHeader_effect]
  have zero : header.reg 5#5 = 0#64 := by simp [header, inputWordHeader_effect]
  have run := runInputBytes_effect 8 header (by decide) eight [] zero
  have word : parsed.reg 5#5 = BitVec.ofNat 64 (ofBE (inputBytes s.mem (s.reg 11#5) 8)) := by
    simpa only [List.nil_append, startMem, head 11#5 (by decide)] using run.1
  have input : parsed.reg 11#5 = s.reg 11#5 + 8#64 := by
    simpa only [head 11#5 (by decide)] using run.2.1
  have output : parsed.reg 25#5 = s.reg 25#5 :=
    (parse_keeps header 8 (by decide) eight _ (by decide +kernel)).trans (head 25#5 (by decide))
  have counter : parsed.reg 28#5 = BitVec.ofNat 64 (n + 1) :=
    (parse_keeps header 8 (by decide) eight _ (by decide +kernel)).trans ((head 28#5 (by decide)).trans count)
  have memory : parsed.mem = s.mem := run.2.2.2.1.trans startMem
  have atStore : parsed.pc = s.pc + 22#64 := by
    have got : parsed.pc = header.pc + 18#64 := run.2.2.2.2
    rw [got, startPC, BitVec.add_assoc]
    rfl
  have savedCount : saved.reg 28#5 = BitVec.ofNat 64 (n+1) := by
    simpa (config := {decide := true}) only [saved, store_effect, Crypto.RISCV64.reg_write,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, ↓reduceIte] using counter
  have savedMemory : saved.mem = s.mem.write64 (s.reg 25#5)
      (BitVec.ofNat 64 (ofBE (inputBytes s.mem (s.reg 11#5) 8))) := by
    simp only [saved, store_effect, Crypto.RISCV64.memory_write, memory, output, word]
  have savedInput : saved.reg 11#5 = s.reg 11#5 + 8#64 := by
    simpa (config := {decide := true}) only [saved, store_effect, Crypto.RISCV64.reg_write,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, ↓reduceIte] using input
  have savedOutput : saved.reg 25#5 = s.reg 25#5 + 8#64 := by
    simp [saved, store_effect, output]
  have savedPC : saved.pc = s.pc + 28#64 := by
    dsimp only [saved]
    rw [store_effect, Crypto.RISCV64.pc_write, Crypto.RISCV64.pc_put,
      Crypto.RISCV64.pc_advance, atStore, BitVec.add_assoc]
    rfl
  have edge := countdown_view saved 28#5 (-0x1e#64) (by decide) n (by omega) savedCount
  dsimp only [runInputWord, inputWordTail]
  rw [execute_append]
  change (execute (countdownCode 28#5 (-0x1e#64)) saved).mem = _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨edge.1.trans savedMemory, (edge.2.1 _ (by decide)).trans savedInput,
    (edge.2.1 _ (by decide)).trans savedOutput, edge.2.2.1, ?_⟩
  rw [edge.2.2.2, savedPC, BitVec.add_assoc]
  by_cases last : n = 0 <;> simp [last]

end Crypto.SHA512Block.RISCV64
