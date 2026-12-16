import Proofs.BlsG2Mul.RISCVStandardSelect

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

def selectLoads : List Op := selectRound.take 2

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem loads_exact : selectLoads =
    [scalar (.load .double 6 28 0) 4, scalar (.load .double 7 29 0) 4] := by
  rw [selectLoads, select_exact]
  rfl

theorem loads_effect (s : CPU) :
    execute selectLoads s =
      {((s.put 6#5 (s.mem.read64 (s.reg 28#5))).put 7#5 (s.mem.read64 (s.reg 29#5)))
        with pc := s.pc + 8#64} := by
  simp (config := {decide := true}) [loads_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    Crypto.RISCV64.Width.load, BitVec.add_assoc]

def selectMix : List Op := (selectRound.drop 2).take 3

theorem mix_exact : selectMix =
    [scalar (.xor 7 7 6) 4, scalar (.and 7 7 5) 4, scalar (.xor 6 6 7) 4] := by
  rw [selectMix, select_exact]
  rfl

theorem mix_effect (s : CPU) :
    let mixed := (s.reg 7#5 ^^^ s.reg 6#5) &&& s.reg 5#5
    execute selectMix s =
      {(s.put 7#5 mixed).put 6#5 (s.reg 6#5 ^^^ mixed) with pc := s.pc + 12#64} := by
  simp (config := {decide := true}) [mix_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg, BitVec.add_assoc]

def selectStore : List Op := (selectRound.drop 5).take 1
def selectAdvance : List Op := (selectRound.drop 6).take 3

theorem store_exact : selectStore = [scalar (.store .double 6 28 0) 4] := by
  rw [selectStore, select_exact]
  rfl

theorem advance_exact : selectAdvance =
    [scalar (.addi 28 28 8) 2, scalar (.addi 29 29 8) 2,
      scalar (.addi 30 30 (-1#64)) 2] := by
  rw [selectAdvance, select_exact]
  rfl

theorem store_effect (s : CPU) :
    execute selectStore s =
      {(s.write (s.mem.write64 (s.reg 28#5) (s.reg 6#5))) with pc := s.pc + 4#64} := by
  simp (config := {decide := true}) [store_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    Crypto.RISCV64.CPU.write, Crypto.RISCV64.Width.store]

theorem advance_effect (s : CPU) :
    execute selectAdvance s =
      {((s.put 28#5 (s.reg 28#5 + 8#64)).put 29#5 (s.reg 29#5 + 8#64)).put
        30#5 (s.reg 30#5 - 1#64) with pc := s.pc + 6#64} := by
  simp (config := {decide := true}) [advance_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc, BitVec.sub_eq_add_neg]

def selectBranch : List Op := selectRound.drop 9

theorem branch_exact : selectBranch = [scalar (.branch .ne 30 0 (-30#64)) 4] := by
  rw [selectBranch, select_exact]
  rfl

theorem branch_effect (s : CPU) :
    execute selectBranch s =
      if s.reg 30#5 != 0#64 then {s with pc := s.pc - 30#64}
      else {s with pc := s.pc + 4#64} := by
  simp (config := {decide := true}) [branch_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    Crypto.RISCV64.Branch.taken, BitVec.sub_eq_add_neg]

theorem select_split : selectRound = selectLoads ++ selectMix ++ selectStore ++ selectAdvance ++ selectBranch := by
  rw [select_exact, loads_exact, mix_exact, store_exact, advance_exact, branch_exact]
  rfl

def loadedState (s : CPU) := execute selectLoads s
def mixedState (s : CPU) := execute selectMix (loadedState s)

theorem mixed_word (s : CPU) :
    (mixedState s).reg 6#5 =
      s.mem.read64 (s.reg 28#5) ^^^
        ((s.mem.read64 (s.reg 29#5) ^^^ s.mem.read64 (s.reg 28#5)) &&& s.reg 5#5) := by
  simp (config := {decide := true}) [mixedState, loadedState, mix_effect, loads_effect,
    Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]

theorem mixed_address (s : CPU) :
    (mixedState s).reg 28#5 = s.reg 28#5 ∧ (mixedState s).mem = s.mem := by
  simp (config := {decide := true}) [mixedState, loadedState, mix_effect, loads_effect,
    Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]

theorem stored_word (s : CPU) :
    (execute selectStore (mixedState s)).mem =
      s.mem.write64 (s.reg 28#5)
        (s.mem.read64 (s.reg 28#5) ^^^
          ((s.mem.read64 (s.reg 29#5) ^^^ s.mem.read64 (s.reg 28#5)) &&& s.reg 5#5)) := by
  rw [store_effect]
  change (mixedState s).mem.write64 ((mixedState s).reg 28#5) ((mixedState s).reg 6#5) = _
  rw [(mixed_address s).1, (mixed_address s).2, mixed_word]

private theorem select_word (a b : BitVec 64) (bit : Bool) :
    a ^^^ ((b ^^^ a) &&& (if bit then -1#64 else 0#64)) =
      if bit then b else a := by
  cases bit with
  | false => simp
  | true =>
    change a ^^^ ((b ^^^ a) &&& BitVec.allOnes 64) = b
    rw [BitVec.and_allOnes, BitVec.xor_comm b a, ← BitVec.xor_assoc, BitVec.xor_self]
    simp

theorem stored_selected (s : CPU) (bit : Bool)
    (mask : s.reg 5#5 = if bit then -1#64 else 0#64) :
    (execute selectStore (mixedState s)).mem =
      s.mem.write64 (s.reg 28#5) (s.mem.read64 (if bit then s.reg 29#5 else s.reg 28#5)) := by
  rw [stored_word, mask, select_word]
  cases bit <;> rfl

private theorem execute_append (a b : List Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by
  unfold execute
  exact List.foldl_append

theorem select_round_memory (s : CPU) (bit : Bool)
    (mask : s.reg 5#5 = if bit then -1#64 else 0#64) :
    (execute selectRound s).mem =
      s.mem.write64 (s.reg 28#5) (s.mem.read64 (if bit then s.reg 29#5 else s.reg 28#5)) := by
  have splitRun : execute selectRound s =
      execute selectBranch (execute selectAdvance (execute selectStore (mixedState s))) := by
    rw [select_split]
    simp only [execute_append, mixedState, loadedState]
  have branchMem (t : CPU) : (execute selectBranch t).mem = t.mem := by
    rw [branch_effect]
    split <;> rfl
  have advanceMem (t : CPU) : (execute selectAdvance t).mem = t.mem := by
    rw [advance_effect]
    rfl
  rw [splitRun, branchMem, advanceMem]
  exact stored_selected s bit mask

#print axioms select_round_memory
#print axioms stored_selected
#print axioms stored_word
#print axioms branch_effect
#print axioms select_split
#print axioms store_effect
#print axioms advance_effect
#print axioms mix_effect
#print axioms loads_effect
end Crypto.BlsG2Mul.Standard.RISCV64
