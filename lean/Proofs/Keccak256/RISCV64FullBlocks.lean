import Proofs.Keccak256.RISCV64Block
import Proofs.Keccak256.LaneBytes

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open EthLib.Cryptography.Hash.Keccak
open EthLib.Base (byteAtOrZero)

def fullBlockCode (roundBody : List Op) : List Op := blockGuard ++ blockCode roundBody

structure FullBlockEntry (base frame input digest : Addr) (message : ByteArray) (cpu : CPU)
    (index : Nat) : Prop where
  pc : cpu.pc = base + 0x28#64
  stack : cpu.reg 2#5 = frame
  pointer : cpu.mem.read64 (frame + 400#64) = input + BitVec.ofNat 64 (RATE_256 * index)
  count : cpu.mem.read64 (frame + 408#64) = BitVec.ofNat 64 (message.size - RATE_256 * index)
  last : cpu.mem.read64 (frame + 416#64) = 0#64
  output : cpu.mem.read64 (frame + 424#64) = digest
  bytes : ∀ offset < message.size, cpu.mem.read8 (input + BitVec.ofNat 64 offset) =
    (byteAtOrZero message offset).toBitVec
  separated : ∀ offset < message.size, FrameOutside frame (input + BitVec.ofNat 64 offset)
  table : ∀ i : Fin ROUNDS, cpu.mem.read64 (wordAddress (base + 0x560#64) i.val) = RC[i].toBitVec
  tableOutside : ∀ (i : Fin ROUNDS) (k : Fin 8), FrameOutside frame
    (wordAddress (base + 0x560#64) i.val + BitVec.ofNat 64 k.val)
  working : stackLanes frame cpu = afterBlocks message index

structure FullBlockReady (base frame input : Addr) (message : ByteArray) (cpu : CPU) (index : Nat) : Prop where
  entry : BlockEntry base (runRoundCode blockGuard cpu)
    (fun lane => Internal.laneAt message (RATE_256 * index + 8 * lane))
    (message.size - RATE_256 * index) false
  stack : (runRoundCode blockGuard cpu).reg 2#5 = frame
  source : (runRoundCode blockGuard cpu).reg 7#5 = input + BitVec.ofNat 64 (RATE_256 * index)


theorem block_guard_fragment : checkFragment 0x28 blockGuard = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem run_full_block {base frame input digest : Addr} {code : List Op} (identified : roundCode = some code)
    (cpu : CPU) (message : ByteArray) (fits : message.size < 2^64)
    (index : Nat) (within : RATE_256 * (index + 1) ≤ message.size)
    (entry : FullBlockEntry base frame input digest message cpu index) :
    let out := runRoundCode (fullBlockCode code) cpu
    FullBlockEntry base frame input digest message out (index + 1) ∧
      (∀ p, FrameOutside frame p → out.mem.cells p = cpu.mem.cells p) ∧
      AddressPath base cpu (fullBlockCode code) ∧ FullBlockReady base frame input message cpu index := by
  let remaining := message.size - RATE_256 * index
  let start := RATE_256 * index
  have blockFits : start + 136 ≤ message.size := by
    simpa [start, Nat.mul_succ, RATE_256] using within
  have entire : 136 ≤ remaining := by dsimp [remaining, start] at blockFits ⊢; omega
  have countFits : remaining < 2^64 := by dsimp [remaining]; omega
  have count : cpu.mem.read64 (cpu.reg 2#5 + 408#64) = BitVec.ofNat 64 remaining := by
    rw [entry.stack]
    exact entry.count
  obtain ⟨atChoice, size, inputSource, rate, savedSp, sameMemory⟩ :=
    blockGuard_effect base cpu remaining countFits entry.pc count
  let guarded := runRoundCode blockGuard cpu
  let blockWord (lane : Nat) := Internal.laneAt message (start + 8 * lane)
  have atAbsorb : guarded.pc = base + 0x8a#64 := by simpa only [if_pos entire] using atChoice
  have source : guarded.reg 7#5 = input + BitVec.ofNat 64 start := by
    rw [inputSource, entry.stack, entry.pointer]
  have frameReg : guarded.reg 2#5 = frame := savedSp.trans entry.stack
  have readAddress (lane : Nat) (i : Fin 8) :
      wordAddress (guarded.reg 7#5) lane + BitVec.ofNat 64 i.val =
        input + BitVec.ofNat 64 (start + 8 * lane + i.val) := by
    rw [source, wordAddress, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]
  have encode : BlockEntry base guarded blockWord remaining false := by
    refine ⟨atAbsorb, rate, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro lane within
      apply read_laneAt
      intro k
      have inside : start + 8 * lane + k.val < message.size := by have := k.isLt; omega
      rw [readAddress, sameMemory]
      exact entry.bytes _ inside
    · intro lane within k
      rw [readAddress, frameReg]
      have out := entry.separated (start + 8 * lane + k.val) (by have := k.isLt; omega)
      change 432 ≤ _ at out
      omega
    · rw [sameMemory, frameReg]
      exact entry.count
    · rw [sameMemory, frameReg]
      exact entry.last
    · rw [sameMemory]
      exact entry.table
    · rw [frameReg]
      exact entry.tableOutside
  obtain ⟨effect, absorbs, _⟩ := run_block identified guarded blockWord remaining false encode
  have guardPath : AddressPath base cpu blockGuard := fragment_path block_guard_fragment entry.pc
  have path : AddressPath base cpu (fullBlockCode code) := guardPath.append absorbs
  have outside (p : Addr) (external : FrameOutside frame p) :
      (runRoundCode (blockCode code) guarded).mem.cells p = cpu.mem.cells p := by
    have outsideGuarded := effect.outside p (by rw [frameReg]; exact external)
    rwa [sameMemory] at outsideGuarded
  simp only [fullBlockCode, runRoundCode_append]
  refine ⟨⟨effect.pc, effect.stack.trans frameReg, ?_, ?_, ?_, ?_, ?_, entry.separated,
    ?_, entry.tableOutside, ?_⟩, outside, path, ⟨encode, frameReg, source⟩⟩
  · rw [← frameReg]
    rw [effect.source, source, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [start, Nat.mul_succ, RATE_256]
  · rw [← frameReg, effect.remaining]
    change BitVec.ofNat 64 remaining - BitVec.ofNat 64 136 = _
    rw [BitVec.ofNat_sub_ofNat_of_le (w := 64) _ _ (by decide) entire]
    congr 1
  · rw [← frameReg, effect.lastAt, frameReg, sameMemory, entry.last]
  · rw [← frameReg, effect.saved, frameReg, sameMemory, entry.output]
  · intro offset inside
    have cells := outside _ (entry.separated offset inside)
    unfold Arm64.Memory.read8
    rw [cells]
    exact entry.bytes offset inside
  · intro i
    rw [← entry.table i]
    exact read64_eq_of_cells _ (fun k => outside _ (entry.tableOutside i k))
  · rw [← frameReg, effect.lanes, frameReg, afterBlocks_succ]
    have before : stackLanes frame guarded = stackLanes frame cpu := by
      have same : guarded.mem = cpu.mem := sameMemory
      unfold stackLanes
      congr 1
      funext lane
      simp [readWord, same]
    rw [before, entry.working]
    congr 1

def fullBlocksCode (roundBody : List Op) : Nat → List Op
  | 0 => []
  | n + 1 => fullBlocksCode roundBody n ++ fullBlockCode roundBody

theorem run_full_blocks {base frame input digest : Addr} {code : List Op}
    (identified : roundCode = some code) (cpu : CPU) (message : ByteArray) (fits : message.size < 2^64)
    (init : FullBlockEntry base frame input digest message cpu 0)
    (n : Nat) (within : n ≤ message.size / RATE_256) :
    let out := runRoundCode (fullBlocksCode code n) cpu
    FullBlockEntry base frame input digest message out n ∧
      (∀ p, FrameOutside frame p → out.mem.cells p = cpu.mem.cells p) ∧
      AddressPath base cpu (fullBlocksCode code n) := by
  induction n with
  | zero => exact ⟨init, fun _ _ => rfl, .nil cpu⟩
  | succ n ih =>
    have cap : RATE_256 * (n + 1) ≤ message.size := by
      rw [Nat.mul_comm]
      exact Nat.le_div_iff_mul_le (by decide : 0 < RATE_256) |>.mp within
    obtain ⟨entry, preserved, earlier⟩ := ih (by omega)
    obtain ⟨exit, more, oneBlock, _⟩ := run_full_block identified _ message fits n cap entry
    rw [fullBlocksCode, runRoundCode_append]
    exact ⟨exit, fun p outside => (more p outside).trans (preserved p outside), earlier.append oneBlock⟩

end Crypto.Keccak256.RISCV64
