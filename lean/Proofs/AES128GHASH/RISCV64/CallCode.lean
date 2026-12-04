import Proofs.AES128GHASH.RISCV64.Serial
import Proofs.AES128GHASH.RISCV64.ReplayMultiply

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (Op)

private theorem run_mapped (ops : List Op) (s : CPU) :
    runGhash (ops.map GhashOp.aes) s = runDecoded ops s := by
  simp only [runGhash, runDecoded, List.foldl_map, GhashOp.step]

private theorem append_run (front back : List GhashOp) (s : CPU) :
    runGhash (front ++ back) s = runGhash back (runGhash front s) := by
  simp only [runGhash, List.foldl_append]

private theorem repeated_run (s : CPU) (n : Nat) :
    runGhash (multiplyCode n) s = runMultiply s n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [multiplyCode, append_run, ih, run_cycle_code, runMultiply]

def blockCode : List GhashOp :=
  prepareBlock.map GhashOp.aes ++ multiplyCode 128 ++ saveProduct.map GhashOp.aes

theorem block_code_run (s : CPU) : runGhash blockCode s = runBlock s := by
  simp only [blockCode, append_run, run_mapped, repeated_run, runBlock]

def gatesCode : List GhashOp := emptyGate.map GhashOp.aes ++ fullGate.map GhashOp.aes

theorem gates_code_run (s : CPU) : runGhash gatesCode s = guarded s := by
  simp only [gatesCode, append_run, run_mapped, guarded]

def fullCycleCode : List GhashOp := gatesCode ++ blockCode

theorem full_cycle_code_run (s : CPU) : runGhash fullCycleCode s = runFullCycle s := by
  simp only [fullCycleCode, append_run, block_code_run, gates_code_run, runFullCycle]

def fullProgram : Nat → List GhashOp
  | 0 => []
  | n + 1 => fullProgram n ++ fullCycleCode

theorem full_program_run (s : CPU) (n : Nat) : runGhash (fullProgram n) s = runFullBlocks s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fullProgram, append_run, ih, full_cycle_code_run, runFullBlocks]

def copyProgram : Nat → List GhashOp
  | 0 => []
  | n + 1 => copyProgram n ++ copyTailByte.map GhashOp.aes

theorem copy_program_run (s : CPU) (n : Nat) : runGhash (copyProgram n) s = runCopies s n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [copyProgram, append_run, ih, run_mapped, runCopies]

def tailCode (length : Nat) : List GhashOp :=
  gatesCode ++ clearTail.map GhashOp.aes ++ copyProgram length ++ selectTail.map GhashOp.aes ++ blockCode

theorem tail_code_run (s : CPU) (length : Nat) :
    runGhash (tailCode length) s = runTailCycle s length := by
  simp only [tailCode, append_run, gates_code_run, run_mapped, copy_program_run,
    block_code_run, runTailCycle, prepareTail]

def bodyCode (size : Nat) : List GhashOp :=
  fullProgram (size / 16) ++ if size % 16 = 0 then [] else tailCode (size % 16)

theorem body_code_run (s : CPU) : runGhash (bodyCode (count s).toNat) s = runBody s := by
  simp only [bodyCode, append_run, full_program_run, runBody]
  split
  · rfl
  · rw [tail_code_run]

def finishCode : List GhashOp :=
  emptyGate.map GhashOp.aes ++ writeResult.map GhashOp.aes ++ stackLeave.map GhashOp.aes

theorem finish_code_run (s : CPU) : runGhash finishCode s = finishBody s := by
  simp only [finishCode, append_run, run_mapped, finishBody]

def callCode (size : Nat) : List GhashOp :=
  enterCode.map GhashOp.aes ++ bodyCode size ++ finishCode

theorem call_code_run (s : CPU) : runGhash (callCode (count s).toNat) s = runCall s := by
  have entryCount : count (runDecoded enterCode s) = count s := entry_keeps s 13#5 (by decide)
  simp only [callCode, append_run, run_mapped, finish_code_run, runCall]
  rw [← entryCount, body_code_run]

#print axioms call_code_run
end AES128GHASH.RV64
