import Proofs.Keccak256.ARM64Block
import Proofs.Keccak256.LaneBytes

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64.Imported
open EthLib.Cryptography.Hash.Keccak
open EthLib.Base (byteAtOrZero)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def fullBlockCode (code : List Arm64.Instr) : List Arm64.Instr := blockGuard ++ blockCode code

structure FullBlockEntry (base frame input output link : Address) (message : ByteArray) (cpu : Arm64.State)
    (index : Nat) : Prop where
  pc : cpu.pc = base + 0x48#64
  stack : cpu.sp = frame
  status : cpu.status = .Running
  access : RoundAccess cpu
  pointer : cpu.readReg64 .x2 = input + BitVec.ofNat 64 (RATE_256 * index)
  length : cpu.readReg64 .x3 = BitVec.ofNat 64 (message.size - RATE_256 * index)
  last : cpu.readReg64 .x4 = 0#64
  output : cpu.readReg64 .x1 = output
  link : cpu.readReg64 .lr = link
  bytes : ∀ i < message.size, cpu.mem.read8 (input + BitVec.ofNat 64 i) = (byteAtOrZero message i).toBitVec
  readable : ∀ start n, start + n ≤ message.size → cpu.mem.canRead (input + BitVec.ofNat 64 start) n = true
  inputOutside : ∀ i < message.size, OutsideFrameWords frame (input + BitVec.ofNat 64 i)
  table : ∀ i : Fin ROUNDS, cpu.mem.read64 (wordAddress (base + 0x5c0#64) i.val) = RC[i].toBitVec
  tableRead : ∀ i : Fin ROUNDS, cpu.mem.canRead (wordAddress (base + 0x5c0#64) i.val) 8 = true
  tableOutside : ∀ i : Fin ROUNDS, ∀ k : Fin 8,
    OutsideFrameWords frame (wordAddress (base + 0x5c0#64) i.val + BitVec.ofNat 64 k.val)
  lanes : lanes cpu = afterBlocks message index

private theorem run_append (a b : List Arm64.Instr) (cpu : Arm64.State) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

theorem entered_block_guard (base : Address) (cpu : Arm64.State) (remaining : Nat)
    (atGuard : cpu.pc = base + 0x48#64) (len : cpu.readReg64 .x3 = BitVec.ofNat 64 remaining)
    (fits : remaining < 2^64) :
    runRoundCode blockGuard cpu =
      (cpu.setPState (Arm64.AddWithCarry64 (cpu.readReg64 .x3) (~~~136#64) true).2).setPC
        (base + (if 136 ≤ remaining then 0xb8#64 else 0x50#64)) := by
  have step := block_guard_effect cpu
  dsimp only at step
  have count : (cpu.readReg64 .x3).toNat = remaining := by rw [len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  rw [atGuard, count] at step
  by_cases full : 136 ≤ remaining <;> simpa only [full, if_true, if_false, BitVec.add_assoc] using step

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem guard_fragment : checkFragment 0x48 blockGuard = true := by decide +kernel

attribute [local irreducible] runRoundCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2900000 in
theorem run_full_block {base frame input output link : Address} {code : List Arm64.Instr}
    (identified : roundCode = some code) (cpu : Arm64.State) (message : ByteArray) (fits : message.size < 2^64)
    (index : Nat) (within : RATE_256 * (index + 1) ≤ message.size)
    (entry : FullBlockEntry base frame input output link message cpu index) :
    let out := runRoundCode (fullBlockCode code) cpu
    FullBlockEntry base frame input output link message out (index + 1) ∧
      (∀ p, OutsideFrameWords frame p → out.mem.cells p = cpu.mem.cells p) ∧
      AddressPath base cpu (fullBlockCode code) := by
  let start := RATE_256 * index
  let left := message.size - start
  have bounded : start + 136 ≤ message.size := by simpa [start, Nat.mul_succ, RATE_256] using within
  have fitsCount : left < 2^64 := by dsimp [left]; omega
  have full : 136 ≤ left := by dsimp [left]; omega
  let guarded := runRoundCode blockGuard cpu
  have guard := entered_block_guard base cpu left entry.pc entry.length fitsCount
  rw [if_pos full] at guard
  have pc : guarded.pc = base + 0xb8#64 := by rw [show guarded = _ from guard]; rfl
  have memory : guarded.mem = cpu.mem := by rw [show guarded = _ from guard]; rfl
  have stack : guarded.sp = cpu.sp := by rw [show guarded = _ from guard]; rfl
  have regs (r : Arm64.Reg) : guarded.readReg64 r = cpu.readReg64 r := by
    rw [show guarded = _ from guard]
    cases cpu; cases r <;> rfl
  have stat : guarded.status = cpu.status := by rw [show guarded = _ from guard]; rfl
  let block (i : Nat) := Internal.laneAt message (start + 8 * i)
  have lanePtr (i : Nat) : wordAddress (guarded.readReg64 .x2) i =
      input + BitVec.ofNat 64 (start + 8 * i) := by
    rw [regs, entry.pointer, wordAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
  have bytePtr (i : Nat) (k : Fin 8) : wordAddress (guarded.readReg64 .x2) i + BitVec.ofNat 64 k.val =
      input + BitVec.ofNat 64 (start + 8 * i + k.val) := by
    rw [lanePtr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have ready : BlockEntry base guarded block := by
    refine ⟨pc, entry.access.rebase stack memory, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i inside
      rw [lanePtr, memory]
      exact entry.readable _ _ (by omega)
    · intro i inside
      apply read_laneAt
      intro k
      rw [bytePtr, memory]
      exact entry.bytes _ (by have := k.isLt; omega)
    · intro i inside k
      rw [bytePtr, stack, entry.stack]
      exact Nat.le_trans (by decide) (afterRegion (entry.inputOutside _ (by have := k.isLt; omega)))
    · rw [memory]; exact entry.tableRead
    · rw [memory]; exact entry.table
    · rw [stack, entry.stack]; exact entry.tableOutside
  let out := runRoundCode (blockCode code) guarded
  obtain ⟨result, blockPath⟩ := run_block identified guarded block ready (stat.trans entry.status)
  have guardPath : AddressPath base cpu blockGuard :=
    fragment_path (checked_fragment guard_fragment) entry.pc (stat.trans entry.status)
  suffices calculated : FullBlockEntry base frame input output link message (runRoundCode (fullBlockCode code) cpu)
      (index + 1) ∧ ∀ p, OutsideFrameWords frame p →
        (runRoundCode (fullBlockCode code) cpu).mem.cells p = cpu.mem.cells p by
    exact ⟨calculated.1, calculated.2, guardPath.append blockPath⟩
  have preserved (p : Address) (apart : OutsideFrameWords frame p) : out.mem.cells p = cpu.mem.cells p := by
    rw [← memory]
    exact result.external p (by rwa [stack, entry.stack])
  simp only [fullBlockCode, run_append]
  change FullBlockEntry base frame input output link message out (index + 1) ∧ _
  refine ⟨⟨?_, result.stack.trans (stack.trans entry.stack), result.status.trans (stat.trans entry.status),
    result.access, ?_, ?_, (result.last.trans (regs _)).trans entry.last,
    (result.output.trans (regs _)).trans entry.output, (result.link.trans (regs _)).trans entry.link,
    ?_, ?_, entry.inputOutside, ?_, ?_, entry.tableOutside, ?_⟩, preserved⟩
  · rw [result.pc, regs, entry.last, if_pos rfl]
    rfl
  · rw [result.data, regs, entry.pointer, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
    rfl
  · rw [result.count, regs, entry.length, show (136#64 : Address) = BitVec.ofNat 64 136 from rfl,
      BitVec.ofNat_sub_ofNat_of_le (w := 64) _ _ (by decide) full]
    congr 1
  · intro i hi
    unfold Arm64.Memory.read8
    rw [preserved _ (entry.inputOutside i hi)]
    exact entry.bytes i hi
  · intro off width inside
    rw [canRead_cells_eq out.mem cpu.mem _ _ (fun k bound => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact preserved _ (entry.inputOutside _ (by omega)))]
    exact entry.readable off width inside
  · intro i
    rw [← entry.table i]
    exact read64_eq_of_cells _ (fun k => preserved _ (entry.tableOutside i k))
  · intro i
    rw [canRead_cells_eq out.mem cpu.mem _ _ (fun k bound => preserved _ (entry.tableOutside i ⟨k, bound⟩))]
    exact entry.tableRead i
  · rw [result.state, afterBlocks_succ]
    have prior : lanes guarded = lanes cpu := by
      unfold lanes
      congr 1
      funext i
      simp only [readWord, stack, memory]
    rw [prior, entry.lanes]
    rfl

def fullBlocksCode (code : List Arm64.Instr) : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => fullBlocksCode code n ++ fullBlockCode code

theorem run_full_blocks {base frame input output link : Address} {code : List Arm64.Instr}
    (identified : roundCode = some code) (cpu : Arm64.State) (message : ByteArray) (fits : message.size < 2^64)
    (entry : FullBlockEntry base frame input output link message cpu 0)
    (n : Nat) (within : n ≤ message.size / RATE_256) :
    let out := runRoundCode (fullBlocksCode code n) cpu
    FullBlockEntry base frame input output link message out n ∧
      (∀ p, OutsideFrameWords frame p → out.mem.cells p = cpu.mem.cells p) ∧
      AddressPath base cpu (fullBlocksCode code n) := by
  induction n with
  | zero =>
    simpa [fullBlocksCode, runRoundCode] using
      (show FullBlockEntry base frame input output link message cpu 0 ∧
        (∀ p, OutsideFrameWords frame p → cpu.mem.cells p = cpu.mem.cells p) ∧ AddressPath base cpu [] from
        ⟨entry, fun _ _ => rfl, .nil cpu⟩)
  | succ n ih =>
    have cap : RATE_256 * (n + 1) ≤ message.size := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by decide : 0 < RATE_256)).mp within
    obtain ⟨previous, preserved, previousPath⟩ := ih (by omega)
    obtain ⟨next, preservedNext, nextPath⟩ := run_full_block identified _ message fits n cap previous
    have path := previousPath.append nextPath
    rw [fullBlocksCode, run_append]
    exact ⟨next, fun p outside => (preservedNext p outside).trans (preserved p outside), path⟩

end Crypto.Keccak256.ARM64
