import Proofs.Keccak256.RISCV64Absorb
import Proofs.Keccak256.RISCV64Entry
import Proofs.Keccak256.RISCV64Return

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (write64_cells_outside)
open EthLib.Cryptography.Hash.Keccak

def FrameOutside (frame p : Addr) : Prop :=
  432 ≤ (p - frame).toNat

theorem frameOutside_words {frame p : Addr} (external : FrameOutside frame p) :
    OutsideFrameWords frame p := by
  intro n inside k hit
  change 432 ≤ (p - frame).toNat at external
  rw [hit, wordAddress_distance frame (by omega : n < 2^61) k] at external
  have := k.isLt
  change 432 ≤ 8 * n + k.val at external
  omega

def blockCode (roundBody : List Op) : List Op :=
  [absorbSetup] ++ absorbPrefix 17 ++ preparePermutation ++ permutationCode roundBody 24 ++ afterBlock

private theorem run_single (cpu : CPU) (instruction : Op) :
    runRoundCode [instruction] cpu = instruction.step cpu := rfl

attribute [local irreducible] runRoundCode

structure BlockEntry (base : Addr) (cpu : CPU) (block : Nat → UInt64) (left : Nat) (last : Bool) : Prop where
  pc : cpu.pc = base + 0x8a#64
  rate : cpu.reg 28#5 = 136#64
  payload : ∀ i < 17, cpu.mem.read64 (wordAddress (cpu.reg 7#5) i) = (block i).toBitVec
  separated : ∀ i < 17, ∀ k : Fin 8,
    136 ≤ (wordAddress (cpu.reg 7#5) i + BitVec.ofNat 64 k.val - cpu.reg 2#5).toNat
  remaining : cpu.mem.read64 (cpu.reg 2#5 + 408#64) = BitVec.ofNat 64 left
  lastAt : cpu.mem.read64 (cpu.reg 2#5 + 416#64) = if last then 1#64 else 0#64
  table : ∀ i : Fin ROUNDS, cpu.mem.read64 (wordAddress (base + 0x560#64) i.val) = RC[i].toBitVec
  tableOutside : ∀ i : Fin ROUNDS, ∀ k : Fin 8, FrameOutside (cpu.reg 2#5)
    (wordAddress (base + 0x560#64) i.val + BitVec.ofNat 64 k.val)

structure BlockExit (base : Addr) (cpu out : CPU) (block : Nat → UInt64) (left : Nat) (last : Bool) : Prop where
  pc : out.pc = base + (if last then 0x53a else 0x28)
  stack : out.reg 2#5 = cpu.reg 2#5
  lanes : stackLanes (cpu.reg 2#5) out = keccakF (Internal.absorbBlock RATE_256
    (stackLanes (cpu.reg 2#5) cpu) (fun offset => block (offset / 8)) 0)
  source : out.mem.read64 (cpu.reg 2#5 + 400#64) = cpu.reg 7#5 + 136#64
  remaining : out.mem.read64 (cpu.reg 2#5 + 408#64) = BitVec.ofNat 64 left - 136#64
  lastAt : out.mem.read64 (cpu.reg 2#5 + 416#64) = cpu.mem.read64 (cpu.reg 2#5 + 416#64)
  saved : out.mem.read64 (cpu.reg 2#5 + 424#64) = cpu.mem.read64 (cpu.reg 2#5 + 424#64)
  outside : ∀ p, FrameOutside (cpu.reg 2#5) p → out.mem.cells p = cpu.mem.cells p

def afterAbsorb (cpu : CPU) : CPU :=
  runRoundCode (absorbPrefix 17) (absorbSetup.step cpu)

def permutationStart (cpu : CPU) : CPU :=
  runRoundCode preparePermutation (afterAbsorb cpu)

structure BlockStages (base : Addr) (cpu : CPU) : Prop where
  absorbPC : (absorbSetup.step cpu).pc = base + 0x8c#64
  absorbIndex : (absorbSetup.step cpu).reg 5#5 = 0#64
  absorbRate : (absorbSetup.step cpu).reg 28#5 = 136#64
  absorbStack : (absorbSetup.step cpu).reg 2#5 = cpu.reg 2#5
  absorbSource : (absorbSetup.step cpu).reg 7#5 = cpu.reg 7#5
  absorbedStack : (afterAbsorb cpu).reg 2#5 = cpu.reg 2#5
  ready : PermutationEntry base (cpu.reg 2#5) (base + 0x560#64) (permutationStart cpu) 0 24


theorem block_fragments :
    checkFragment 0x8a [absorbSetup] = true ∧ checkFragment 0xaa preparePermutation = true ∧
      checkFragment 0x530 afterBlock = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5200000 in
theorem run_block {base : Addr} {code : List Op} (identified : roundCode = some code)
    (cpu : CPU) (block : Nat → UInt64) (left : Nat) (last : Bool)
    (entry : BlockEntry base cpu block left last) :
    BlockExit base cpu (runRoundCode (blockCode code) cpu) block left last ∧
      AddressPath base cpu (blockCode code) ∧ BlockStages base cpu := by
  let frame := cpu.reg 2#5
  let table := base + 0x560#64
  let ready := absorbSetup.step cpu
  have atAbsorb : ready.pc = base + 0x8c#64 := by
    change cpu.pc + 2#64 = _
    rw [entry.pc, BitVec.add_assoc]
    rfl
  have readyReg (r : Crypto.RISCV64.Reg) (different : r ≠ 5#5) : ready.reg r = cpu.reg r := by
    change ((cpu.advance 2).put 5#5 (cpu.reg 0#5 + 0#64)).reg r = _
    rw [Crypto.RISCV64.reg_put, if_neg different]
    split
    next zero => subst r; rfl
    next => rfl
  have index : ready.reg 5#5 = 0#64 := by
    simp (config := { decide := true }) [ready, absorbSetup, Op.step, HMACSHA256.RISCV64.Op.step,
      Instruction.step, show cpu.reg 0#5 = 0#64 by rfl]
  have readyRate := (readyReg 28#5 (by decide)).trans entry.rate
  have readyStack : ready.reg 2#5 = frame := readyReg 2#5 (by decide)
  have readySource : ready.reg 7#5 = cpu.reg 7#5 := readyReg 7#5 (by decide)
  have readyMemory : ready.mem = cpu.mem := rfl
  have readyApart (i : Nat) (inside : i < 17) (k : Fin 8) :
      136 ≤ (wordAddress (ready.reg 7#5) i + BitVec.ofNat 64 k.val - ready.reg 2#5).toNat := by
    rw [readyReg 7#5 (by decide), readyReg 2#5 (by decide)]
    exact entry.separated i inside k
  have absorption := absorb_prefix base ready atAbsorb index readyRate readyApart 17 (by decide)
  let absorbed := runRoundCode (absorbPrefix 17) ready
  have absorbedStack : absorbed.reg 2#5 = frame := absorption.stack.trans readyStack
  have absorbedSource : absorbed.reg 7#5 = cpu.reg 7#5 := absorption.source.trans readySource
  have atPrepare : absorbed.pc = base + 0xaa#64 := absorption.pc
  have absFrame (p : Addr) (external : 136 ≤ (p - frame).toNat) :
      absorbed.mem.cells p = cpu.mem.cells p := by
    have same := absorption.frame p (by rwa [readyStack])
    exact same.trans (congrArg (fun m : Arm64.Memory => m.cells p) readyMemory)
  have sameWord (n : Nat) (within : 17 ≤ n) (bound : n < 2^61) :
      absorbed.mem.read64 (wordAddress frame n) = cpu.mem.read64 (wordAddress frame n) := by
    apply read64_eq_of_cells
    intro k
    apply absFrame
    rw [wordAddress_distance frame bound k]
    omega
  let data := cpu.reg 7#5 + 136#64
  let count := BitVec.ofNat 64 left - 136#64
  obtain ⟨atPermutation, stack, constant, counter, stores⟩ :=
    preparePermutation_effect base absorbed atPrepare absorption.rate
  let prepared := runRoundCode preparePermutation absorbed
  have oldRemaining : absorbed.mem.read64 (absorbed.reg 2#5 + 408#64) = BitVec.ofNat 64 left := by
    rw [absorbedStack]
    change absorbed.mem.read64 (wordAddress frame 51) = _
    rw [sameWord 51 (by decide) (by decide)]
    exact entry.remaining
  have preparedMemory : prepared.mem =
      (absorbed.mem.write64 (wordAddress frame 50) data).write64 (wordAddress frame 51) count := by
    rw [oldRemaining, absorbedStack, absorbedSource] at stores
    exact stores
  have preserved (n : Nat) (bound : n < 2^61) (before : n ≠ 50) (after : n ≠ 51) :
      prepared.mem.read64 (wordAddress frame n) = absorbed.mem.read64 (wordAddress frame n) := by
    rw [preparedMemory]
    rw [readWord_write_outside _ _ _ _ (wordAddress_ne_of_bounds bound (by decide) after)]
    rw [readWord_write_outside _ _ _ _ (wordAddress_ne_of_bounds bound (by decide) before)]
  have prepFrame (p : Addr) (external : FrameOutside frame p) :
      prepared.mem.cells p = cpu.mem.cells p := by
    rw [preparedMemory]
    have far : 432 ≤ (p - frame).toNat := external
    rw [write64_cells_outside _ _ _ _ (outside_word_of_distance (by decide : 51 < 2^61) (by omega)),
      write64_cells_outside _ _ _ _ (outside_word_of_distance (by decide : 50 < 2^61) (by omega))]
    exact absFrame p (by omega)
  have permutationReady : PermutationEntry base frame table prepared 0 24 := by
    refine ⟨atPermutation, stack.trans (absorption.stack.trans (readyReg 2#5 (by decide))), ?_, counter, ?_, ?_⟩
    · simpa [table, wordAddress] using constant
    · intro i
      rw [← entry.table i]
      exact read64_eq_of_cells _ (fun k => prepFrame _ (entry.tableOutside i k))
    · exact fun i k => frameOutside_words (entry.tableOutside i k)
  obtain ⟨rounds, finished, outside, permutationPath⟩ :=
    run_permutation identified 24 0 prepared (by decide) permutationReady
  let permuted := runRoundCode (permutationCode code 24) prepared
  have permWord (n : Nat) (extent : n < 2^61) (metadata : 50 ≤ n) :
      permuted.mem.read64 (wordAddress frame n) = prepared.mem.read64 (wordAddress frame n) := by
    apply read64_eq_of_cells
    intro k
    apply outside
    intro j inside byte hit
    exact wordAddress_ne_of_bounds extent (by omega) (by omega : n ≠ j) k byte hit
  have lastAt : permuted.mem.read64 (permuted.reg 2#5 + 416#64) = if last then 1#64 else 0#64 := by
    rw [finished.stack]
    change permuted.mem.read64 (wordAddress frame 52) = _
    rw [permWord 52 (by decide) (by decide), preserved 52 (by decide) (by decide) (by decide),
      sameWord 52 (by decide) (by decide)]
    exact entry.lastAt
  obtain ⟨pc, stackOut, mem⟩ := afterBlock_effect base permuted last finished.pc lastAt
  have state : stackLanes frame prepared =
      Internal.absorbBlock RATE_256 (stackLanes frame cpu) (fun offset => block (offset / 8)) 0 := by
    apply absorb_words
    intro n bound
    have written : absorbed.mem.read64 (wordAddress frame n) =
        cpu.mem.read64 (wordAddress frame n) ^^^
          (if n < 17 then cpu.mem.read64 (wordAddress (cpu.reg 7#5) n) else 0#64) := by
      simpa only [readyStack, readySource, readyMemory] using absorption.lanes n bound
    apply UInt64.toBitVec_inj.mp
    simp only [readWord, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_xor]
    rw [preserved n (by omega) (by omega) (by omega)]
    rw [written]
    by_cases used : n < 17
    · simp only [if_pos used, Nat.zero_add, show 8 * n / 8 = n by omega, entry.payload n used]
    · simp [used]
  have path : AddressPath base cpu (blockCode code) := by
    have absorbStart : AddressPath base cpu [absorbSetup] := fragment_path block_fragments.1 entry.pc
    have preparePath : AddressPath base absorbed preparePermutation := fragment_path block_fragments.2.1 atPrepare
    have exitPath : AddressPath base permuted afterBlock := fragment_path block_fragments.2.2 finished.pc
    unfold blockCode
    refine (((absorbStart.append ?_).append ?_).append ?_).append ?_
    · rw [run_single]; exact absorption.path
    · simp only [runRoundCode_append, run_single]; exact preparePath
    · simp only [runRoundCode_append, run_single]; exact permutationPath
    · simp only [runRoundCode_append, run_single]; exact exitPath
  refine ⟨?_, path, ⟨atAbsorb, index, readyRate, readyStack, readySource, absorbedStack, permutationReady⟩⟩
  simp only [blockCode, runRoundCode_append, run_single]
  change BlockExit base cpu (runRoundCode afterBlock permuted) block left last
  refine ⟨pc, stackOut.trans finished.stack, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold stackLanes
    rw [show (fun lane => readWord frame (runRoundCode afterBlock permuted) (.stack lane)) =
      (fun lane => readWord frame permuted (.stack lane)) from by
        funext lane
        simp only [readWord, mem]]
    change stackLanes frame permuted = _
    rw [rounds, roundLoop_eq, state]
    rfl
  · rw [mem]
    change permuted.mem.read64 (wordAddress frame 50) = _
    rw [permWord 50 (by decide) (by decide), preparedMemory,
      readWord_write_outside _ _ _ _ (wordAddress_ne_of_bounds (by decide : 50 < 2^61)
        (by decide : 51 < 2^61) (by decide : 50 ≠ 51)), readWord_write_same]
  · rw [mem]
    change permuted.mem.read64 (wordAddress frame 51) = _
    rw [permWord 51 (by decide) (by decide), preparedMemory, readWord_write_same]
  · rw [mem]
    change permuted.mem.read64 (wordAddress frame 52) = _
    rw [permWord 52 (by decide) (by decide), preserved 52 (by decide) (by decide) (by decide),
      sameWord 52 (by decide) (by decide)]
    rfl
  · rw [mem]
    change permuted.mem.read64 (wordAddress frame 53) = _
    rw [permWord 53 (by decide) (by decide), preserved 53 (by decide) (by decide) (by decide),
      sameWord 53 (by decide) (by decide)]
    rfl
  · intro p external
    rw [mem]
    exact (outside p (frameOutside_words external)).trans (prepFrame p external)

end Crypto.Keccak256.RISCV64
