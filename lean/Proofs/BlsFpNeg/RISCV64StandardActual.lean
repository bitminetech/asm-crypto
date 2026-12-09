import Proofs.BlsFpNeg.RISCV64StandardReplay
import Proofs.BlsFpNeg.RISCV64StandardPrefix
import Proofs.BlsFpNeg.EthLibAdapter
import Proofs.HMACSHA256.ARM64Memory
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.BlsFpNeg.RISCV64.Standard.Actual

open Crypto.BlsFpNeg Crypto.BlsFpNeg.RISCV64.Standard

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add (Word)
open Crypto.X25519.Add.RISCV64 (scalar flagValue execute_append)
open Crypto.Curve25519Sub (subWord)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)

def zeroStatus : Op := scalar (.addi 10 0 0) 2
def program : List Op := prepare ++ body ++ [zeroStatus, scalar .ret 2]

theorem decoded_exact :
    (Crypto.BlsFpNeg.StandardImage.riscvInstructions.drop 3).mapM Crypto.Poly1305.RISCV64.decodeChunk = some program := by
  decide +kernel

def nthWord (w : Words) : Nat → Word
  | 0 => w.w0
  | 1 => w.w1
  | 2 => w.w2
  | 3 => w.w3
  | 4 => w.w4
  | _ => w.w5

def writeResult (m : Arm64.Memory) (addr : Addr) (w : Words) : Arm64.Memory :=
  Crypto.HMACSHA256.ARM64.writeWords m addr (nthWord w) 6

private def inputReg : Nat → Reg
  | 0 => 13
  | 1 => 14
  | 2 => 15
  | 3 => 16
  | 4 => 17
  | _ => 5

private def codeUpTo : Nat → List Op
  | 0 => []
  | n + 1 => codeUpTo n ++ word (inputReg n) (BitVec.ofNat 64 (8 * n))

private def borrowAt (p x : Words) : Nat → Bool
  | 0 => false
  | n + 1 => (subWord (nthWord p n) (nthWord x n) (borrowAt p x n)).2

private def valueAt (p x : Words) (mask : Word) (n : Nat) : Word :=
  (subWord (nthWord p n) (nthWord x n) (borrowAt p x n)).1 &&& mask

private theorem registers (i : Nat) :
    inputReg i ≠ 28#5 ∧ inputReg i ≠ 29#5 ∧ inputReg i ≠ 0#5 ∧ inputReg i ≠ 7#5 ∧ inputReg i ≠ 30#5 := by
  rcases i with _ | _ | _ | _ | _ | _ <;> simp [inputReg] <;> decide +kernel

private theorem read_nth (s : CPU) (addr : Addr) (i : Nat) (inside : i < 6) :
    nthWord (memoryWords s addr) i = s.mem.read64 (addr + BitVec.ofNat 64 (8 * i)) := by
  interval_cases i <;> simp [nthWord, memoryWords]

private theorem input_nth (s : CPU) (i : Nat) :
    nthWord (inputWords s) i = s.reg (inputReg i) := by
  rcases i with _ | _ | _ | _ | _ | _ <;> rfl

private theorem word_context (s : CPU) (r : Reg) (off : Addr) (keep : r ∉ [7#5, 28#5, 29#5, 30#5]) :
    ∀ input, (execute (word input off) s).reg r = s.reg r := by
  intro input
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at keep
  by_cases zero : r = 0#5
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · simp (config := {decide := true}) [word, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, keep.1, keep.2.1, keep.2.2.1,
      keep.2.2.2, Ne.symm keep.1, Ne.symm keep.2.1, Ne.symm keep.2.2.1, Ne.symm keep.2.2.2, zero]

private theorem word_inputs (s : CPU) (r : Reg) (off : Addr) :
    inputWords (execute (word r off) s) = inputWords s := by
  unfold inputWords
  change Words.mk ((execute (word r off) s).reg 13#5) ((execute (word r off) s).reg 14#5)
    ((execute (word r off) s).reg 15#5) ((execute (word r off) s).reg 16#5)
    ((execute (word r off) s).reg 17#5) ((execute (word r off) s).reg 5#5) = _
  simp only [word_context _ 13#5 _ (by decide) r, word_context _ 14#5 _ (by decide) r,
    word_context _ 15#5 _ (by decide) r, word_context _ 16#5 _ (by decide) r,
    word_context _ 17#5 _ (by decide) r, word_context _ 5#5 _ (by decide) r]
  rfl

private theorem read_pool_after_writes (m : Arm64.Memory) (dst pool : Addr) (val : Nat → Word)
    (dstValid : (Region.mk dst 48).Valid) (poolValid : (Region.mk pool 48).Valid)
    (disjoint : (Region.mk dst 48).Disjoint (Region.mk pool 48))
    (n i : Nat) (nFit : n ≤ 6) (iFit : i < 6) :
    (Crypto.HMACSHA256.ARM64.writeWords m dst val n).read64 (pool + BitVec.ofNat 64 (8 * i)) =
      m.read64 (pool + BitVec.ofNat 64 (8 * i)) := by
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  have sub : (Region.mk pool 48).Contains (pool + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ poolValid _ (by
      change 8 * i + j.val < 48
      have := j.isLt
      omega)
  have out := caller_outside_delta _ dstValid _ (fun hit => disjoint _ ⟨hit, sub⟩)
  change 48 ≤ (pool + BitVec.ofNat 64 (8*i) + BitVec.ofNat 64 j.val - dst).toNat at out
  omega

structure BodyEffect (s : CPU) (n : Nat) : Prop where
  memory : (execute (codeUpTo n) s).mem =
    Crypto.HMACSHA256.ARM64.writeWords s.mem (s.reg 10#5)
      (valueAt (memoryWords s (s.reg 11#5)) (inputWords s) (s.reg 6#5)) n
  borrow : (execute (codeUpTo n) s).reg 7#5 =
    flagValue (borrowAt (memoryWords s (s.reg 11#5)) (inputWords s) n)
  input : inputWords (execute (codeUpTo n) s) = inputWords s
  dst : (execute (codeUpTo n) s).reg 10#5 = s.reg 10#5
  pool : (execute (codeUpTo n) s).reg 11#5 = s.reg 11#5
  mask : (execute (codeUpTo n) s).reg 6#5 = s.reg 6#5
  link : (execute (codeUpTo n) s).reg 1#5 = s.reg 1#5

private theorem body_effect (s : CPU) (borrow : s.reg 7#5 = flagValue false)
    (dstValid : (Region.mk (s.reg 10#5) 48).Valid) (poolValid : (Region.mk (s.reg 11#5) 48).Valid)
    (separate : (Region.mk (s.reg 10#5) 48).Disjoint (Region.mk (s.reg 11#5) 48))
    (n : Nat) (bound : n ≤ 6) : BodyEffect s n := by
  induction n with
  | zero => exact ⟨rfl, borrow, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    have previous := ih (by omega)
    let before := execute (codeUpTo n) s
    let off : Addr := BitVec.ofNat 64 (8 * n)
    let words := memoryWords s (s.reg 11#5)
    let prior := borrowAt words (inputWords s) n
    have fromPool : before.mem.read64 (before.reg 11#5 + off) = nthWord words n := by
      rw [previous.pool, previous.memory, read_nth _ _ _ (by omega)]
      exact read_pool_after_writes _ _ _ _ dstValid poolValid separate n n (by omega) (by omega)
    have fromInput : before.reg (inputReg n) = nthWord (inputWords s) n := by rw [← input_nth, previous.input]
    obtain ⟨store, carry, _⟩ := word_effect before (inputReg n) off prior previous.borrow
      (registers n).1 (registers n).2.1 (registers n).2.2.1
    have seq : execute (codeUpTo (n+1)) s = execute (word (inputReg n) off) before := by
      rw [codeUpTo, execute_append]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [seq, store, fromPool, fromInput, previous.memory, previous.dst, previous.mask]
      rfl
    · rw [seq, carry, fromPool, fromInput]
      rfl
    · rw [seq, word_inputs, previous.input]
    · rw [seq, word_context _ _ _ (by decide), previous.dst]
    · rw [seq, word_context _ _ _ (by decide), previous.pool]
    · rw [seq, word_context _ _ _ (by decide), previous.mask]
    · rw [seq, word_context _ _ _ (by decide), previous.link]

private theorem mask_words (w : Words) (i : Nat) (inside : i < 6) :
    valueAt modulusWords w (nonzeroMask w) i = nthWord (negateWords w) i := by
  interval_cases i <;> rfl

private theorem writeWords_congr (m : Arm64.Memory) (dst : Addr) (a b : Nat → Word) (n : Nat)
    (h : ∀ i < n, a i = b i) :
    Crypto.HMACSHA256.ARM64.writeWords m dst a n = Crypto.HMACSHA256.ARM64.writeWords m dst b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Crypto.HMACSHA256.ARM64.writeWords, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem execute_one (op : Op) (s : CPU) : execute [op] s = op.step s := rfl

attribute [local irreducible] execute

private theorem body_exact : body = codeUpTo 6 := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem serial (s : CPU)
    (pool : memoryWords s (s.pc + BitVec.ofNat 64 riscvModulusOffset) = modulusWords)
    (valid : (memoryWords s (s.reg 11#5)).value < modulus)
    (dstValid : (Region.mk (s.reg 10#5) 48).Valid)
    (poolValid : (Region.mk (s.pc + BitVec.ofNat 64 riscvModulusOffset) 48).Valid)
    (separate : (Region.mk (s.reg 10#5) 48).Disjoint (Region.mk (s.pc + BitVec.ofNat 64 riscvModulusOffset) 48)) :
    let input := memoryWords s (s.reg 11#5)
    let answer := negateWords input
    let out := execute program s
    out.mem = writeResult s.mem (s.reg 10#5) answer ∧
      out.pc = s.reg 1#5 &&& ~~~(1#64) ∧ out.reg 10#5 = 0#64 ∧ Result input.bytes answer.bytes := by
  let before := execute prepare s
  obtain ⟨input, mask, table, borrow, dst, link, memory, _⟩ := prepare_effect s
  have dstBefore : (Region.mk (before.reg 10#5) 48).Valid := by
    change (Region.mk ((execute prepare s).reg 10#5) 48).Valid
    rw [dst]
    exact dstValid
  have poolBefore : (Region.mk (before.reg 11#5) 48).Valid := by
    change (Region.mk ((execute prepare s).reg 11#5) 48).Valid
    rw [table]
    exact poolValid
  have separateBefore : (Region.mk (before.reg 10#5) 48).Disjoint (Region.mk (before.reg 11#5) 48) := by
    change (Region.mk ((execute prepare s).reg 10#5) 48).Disjoint (Region.mk ((execute prepare s).reg 11#5) 48)
    rw [dst, table]
    exact separate
  have holds := body_effect before borrow dstBefore poolBefore separateBefore 6 (by decide)
  let after := execute (codeUpTo 6) before
  have bodyMemory := holds.memory
  change after.mem = _ at bodyMemory
  have poolWords : memoryWords before (before.reg 11#5) = modulusWords := by
    change before.reg 11#5 = _ at table
    rw [table]
    simp only [memoryWords, show before.mem = s.mem from memory] at pool ⊢
    exact pool
  have seq : execute program s = (scalar .ret 2).step (zeroStatus.step after) := by
    simp only [program, execute_append, body_exact, execute, List.foldl_cons, List.foldl_nil, after, before]
  dsimp only
  rw [seq]
  refine ⟨?_, ?_, ?_, negateWords_reference _ valid⟩
  · change after.mem = _
    rw [bodyMemory]
    change _ = writeResult s.mem _ _
    change inputWords before = _ at input
    change before.reg 6#5 = _ at mask
    change before.mem = s.mem at memory
    change before.reg 10#5 = _ at dst
    rw [poolWords, input, mask, memory, dst, writeResult]
    exact writeWords_congr _ _ _ _ _ (mask_words _)
  · simp (config := {decide := true}) [zeroStatus, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step]
    change before.reg 1#5 = _ at link
    rw [holds.link, link]
  · simp (config := {decide := true}) [zeroStatus, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step]
    change ((after.advance 2).put 10#5 (after.reg 0#5)).reg 10#5 = _
    rw [Crypto.RISCV64.reg_put]
    simpa using Crypto.RISCV64.reg_zero after

def fullCode : List Op := entryMoves ++ program

theorem full_decoded_exact :
    Crypto.BlsFpNeg.StandardImage.riscvInstructions.mapM Crypto.Poly1305.RISCV64.decodeChunk = some fullCode := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem entry_serial (s : CPU)
    (pool : memoryWords (execute entryMoves s)
      ((execute entryMoves s).pc + BitVec.ofNat 64 riscvModulusOffset) = modulusWords)
    (valid : (memoryWords s (s.reg 10#5)).value < modulus)
    (dstValid : (Region.mk ((execute entryMoves s).reg 10#5) 48).Valid)
    (poolValid : (Region.mk ((execute entryMoves s).pc + BitVec.ofNat 64 riscvModulusOffset) 48).Valid)
    (separate : (Region.mk ((execute entryMoves s).reg 10#5) 48).Disjoint
      (Region.mk ((execute entryMoves s).pc + BitVec.ofNat 64 riscvModulusOffset) 48)) :
    let input := memoryWords s (s.reg 10#5)
    let out := execute fullCode s
    out.mem = writeResult s.mem (s.reg 11#5) (negateWords input) ∧
      out.pc = s.reg 1#5 &&& ~~~(1#64) ∧ out.reg 10#5 = 0#64 ∧
      (negateWords input).value = ethlibReference input.bytes := by
  obtain ⟨dst, src, link, _, mem, _⟩ := prefix_effect s
  have values (p : Addr) : memoryWords (execute entryMoves s) p = memoryWords s p := by
    simp [memoryWords, mem]
  have bounded : (memoryWords (execute entryMoves s) ((execute entryMoves s).reg 11#5)).value < modulus := by
    rw [src, values]; exact valid
  have core := serial (execute entryMoves s) pool bounded dstValid poolValid separate
  simp only [fullCode, execute_append]
  rw [mem, dst, src, link, values] at core
  exact ⟨core.1, core.2.1, core.2.2.1, negateWords_ethlib _ valid⟩

#print axioms entry_serial
end Crypto.BlsFpNeg.RISCV64.Standard.Actual
