import Proofs.Keccak256.RISCV64FullBlocks
import Proofs.Keccak256.RISCV64PrepareTail
import Proofs.HMACSHA256.EncodedByteList

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.HMACSHA256 (outside_span_of_offset copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_outside)
open Crypto.ARM64.Imported (memoryBytes32)
open EthLib.Cryptography.Hash.Keccak

def finalBlockCode (roundBody : List Op) (remainder : Nat) : List Op :=
  blockGuard ++ tailCode remainder ++ blockCode roundBody

theorem TailOutside.of_frame {frame p : Addr} (outside : FrameOutside frame p) : TailOutside frame p := by
  change 432 ≤ (p - frame).toNat at outside
  refine ⟨?_, ?_, ?_⟩
  · rw [show (200#64 : Addr) = BitVec.ofNat 64 200 by rfl, copy_offset_distance _ _ _ (by omega)]
    omega
  · rw [show (408#64 : Addr) = BitVec.ofNat 64 408 by rfl, copy_offset_distance _ _ _ (by omega)]
    omega
  · rw [show (416#64 : Addr) = BitVec.ofNat 64 416 by rfl, copy_offset_distance _ _ _ (by omega)]
    omega

private theorem TailOutside.at_stack_word (frame : Addr) {i : Nat}
    (kept : i < 25 ∨ i = 53) (k : Fin 8) :
    TailOutside frame (wordAddress frame i + BitVec.ofNat 64 k.val) := by
  rw [wordAddress_byte]
  have small := k.isLt
  refine ⟨outside_span_of_offset _ _ 200 136 (by omega) (by decide) (by omega),
    outside_span_of_offset _ _ 408 8 (by omega) (by decide) (by omega),
    outside_span_of_offset _ _ 416 8 (by omega) (by decide) (by omega)⟩

structure FinalBlockExit (base frame digest : Addr) (message : ByteArray) (cpu out : CPU) : Prop where
  pc : out.pc = base + 0x53a#64
  stack : out.reg 2#5 = frame
  output : out.mem.read64 (frame + 424#64) = digest
  state : stackLanes frame out = keccakF (beforeFinalPermutation message)
  outside : ∀ p, FrameOutside frame p → out.mem.cells p = cpu.mem.cells p

private theorem remaining_count (message : ByteArray) :
    message.size - RATE_256 * (message.size / RATE_256) = message.size % RATE_256 := by
  have division := Nat.div_add_mod message.size RATE_256
  omega

attribute [local irreducible] runRoundCode

def finalPrepared (cpu : CPU) (n : Nat) : CPU := runRoundCode (tailCode n) (runRoundCode blockGuard cpu)

structure FinalStages (base frame input : Addr) (message : ByteArray) (cpu : CPU) : Prop where
  tail : TailEntry base (runRoundCode blockGuard cpu) message
  tailStack : (runRoundCode blockGuard cpu).reg 2#5 = frame
  tailSource : (runRoundCode blockGuard cpu).reg 7#5 = input + BitVec.ofNat 64 (RATE_256 * (message.size / RATE_256))
  block : BlockEntry base (finalPrepared cpu (message.size % RATE_256)) (finalLane message) 136 true
  blockStack : (finalPrepared cpu (message.size % RATE_256)).reg 2#5 = frame
  blockSource : (finalPrepared cpu (message.size % RATE_256)).reg 7#5 = frame + 200#64


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem run_final_block {base frame input digest : Addr} {code : List Op} (identified : roundCode = some code)
    (cpu : CPU) (message : ByteArray) (entry : FullBlockEntry base frame input digest message cpu
      (message.size / RATE_256)) :
    FinalBlockExit base frame digest message cpu (runRoundCode (finalBlockCode code (message.size % RATE_256)) cpu) ∧
      AddressPath base cpu (finalBlockCode code (message.size % RATE_256)) ∧
      FinalStages base frame input message cpu := by
  let rem := message.size % RATE_256
  let start := RATE_256 * (message.size / RATE_256)
  have short : rem < 136 := Nat.mod_lt _ (by decide)
  have count : cpu.mem.read64 (cpu.reg 2#5 + 408#64) = BitVec.ofNat 64 rem := by
    rw [entry.stack, entry.count, remaining_count]
  obtain ⟨pc, size, source, rate, sp, earlyMemory⟩ :=
    blockGuard_effect base cpu rem (by omega) entry.pc count
  let guarded := runRoundCode blockGuard cpu
  have tailSource : guarded.reg 7#5 = input + BitVec.ofNat 64 start := by
    rw [source, entry.stack, entry.pointer]
  have guardSP : guarded.reg 2#5 = frame := sp.trans entry.stack
  have address (i : Nat) : guarded.reg 7#5 + BitVec.ofNat 64 i =
      input + BitVec.ofNat 64 (start + i) := by
    rw [tailSource, BitVec.add_assoc, ← BitVec.ofNat_add]
  have inMessage (i : Nat) (inside : i < rem) : start + i < message.size := by
    have division := Nat.div_add_mod message.size RATE_256
    change start + rem = message.size at division
    omega
  have ready : TailEntry base guarded message := by
    refine ⟨by simpa only [if_neg (by omega : ¬136 ≤ rem)] using pc, size, rate, ?_, ?_⟩
    · intro i inside
      rw [address, earlyMemory]
      exact entry.bytes _ (inMessage _ inside)
    · intro i inside
      rw [address, scratchAddress, guardSP]
      have outside := (TailOutside.of_frame (entry.separated _ (inMessage _ inside))).1
      exact outside
  let prepared := runRoundCode (tailCode rem) guarded
  obtain ⟨ended, tailPath, _⟩ := prepare_tail guarded message ready
  have preparedSp : prepared.reg 2#5 = frame := ended.stack.trans guardSP
  have memory (p : Addr) (outside : TailOutside frame p) : prepared.mem.cells p = cpu.mem.cells p := by
    rw [← earlyMemory]
    exact ended.outside p (by rw [guardSP]; exact outside)
  have word (i : Nat) (kept : i < 25 ∨ i = 53) :
      prepared.mem.read64 (wordAddress frame i) = cpu.mem.read64 (wordAddress frame i) := by
    apply read64_eq_of_cells
    intro k
    exact memory _ (TailOutside.at_stack_word frame kept k)
  have blockEntry : BlockEntry base prepared (finalLane message) 136 true := by
    refine ⟨ended.pc, ended.rate, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i within
      rw [ended.source]
      exact ended.words i within
    · intro i within k
      rw [ended.source, scratchAddress, guardSP, preparedSp]
      rw [wordAddress_byte, BitVec.add_assoc, ← BitVec.ofNat_add]
      change 136 ≤ (frame + BitVec.ofNat 64 (200 + (8 * i + k.val)) - frame).toNat
      rw [Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := k.isLt; omega : 200 + (8 * i + k.val) < 2^64)]
      omega
    · rw [ended.stack]
      exact ended.remaining
    · rw [ended.stack]
      exact ended.last
    · intro i
      rw [← entry.table i]
      exact read64_eq_of_cells _ (fun k => memory _ (TailOutside.of_frame (entry.tableOutside i k)))
    · intro i k
      rw [preparedSp]
      exact entry.tableOutside i k
  obtain ⟨effected, blockPath, _⟩ := run_block identified prepared (finalLane message) 136 true blockEntry
  have guardPath : AddressPath base cpu blockGuard := fragment_path block_guard_fragment entry.pc
  have path : AddressPath base cpu (finalBlockCode code rem) := by
    unfold finalBlockCode
    refine (guardPath.append tailPath).append ?_
    rw [runRoundCode_append]
    exact blockPath
  refine ⟨?_, path, ⟨ready, guardSP, tailSource, blockEntry, preparedSp, ?_⟩⟩
  swap
  · change prepared.reg 7#5 = _
    rw [ended.source, scratchAddress, guardSP]
  simp only [finalBlockCode, runRoundCode_append]
  change FinalBlockExit base frame digest message cpu (runRoundCode (blockCode code) prepared)
  refine ⟨effected.pc, effected.stack.trans preparedSp, ?_, ?_, ?_⟩
  · rw [← preparedSp, effected.saved, preparedSp]
    change prepared.mem.read64 (wordAddress frame 53) = _
    rw [word 53 (.inr rfl)]
    exact entry.output
  · rw [← preparedSp, effected.lanes, preparedSp]
    have oldState : stackLanes frame prepared = afterBlocks message (message.size / RATE_256) := by
      rw [← entry.working]
      apply stateLane_ext
      intro i regular
      simp only [stackLanes, stateLane_ofLanes _ regular, readWord, word i (.inl regular)]
    rw [oldState, absorb_final_words]
  · intro p outside
    exact (effected.outside p (by rw [preparedSp]; exact outside)).trans
      (memory p (TailOutside.of_frame outside))

theorem squeeze_return {base frame digest : Addr} {message : ByteArray} {cpu final : CPU}
    (entry : FinalBlockExit base frame digest message cpu final) :
    let out := runRoundCode returnCode final
    out.reg 10#5 = 0#64 ∧ out.reg 2#5 = frame + 432#64 ∧ out.pc = final.reg 1#5 &&& ~~~(1#64) ∧
      memoryBytes32 out.mem digest = (keccak256 message).map UInt8.toBitVec ∧
      ∀ p, FrameOutside frame p → 32 ≤ (p - digest).toNat → out.mem.cells p = cpu.mem.cells p := by
  obtain ⟨status, sp, pc, mem⟩ := return_effect final
  refine ⟨status, by rw [sp, entry.stack], pc, ?_, ?_⟩
  · rw [mem, entry.stack, entry.output, reference_eq_squeeze]
    have same := writeWords_congr final.mem digest
      (fun lane => final.mem.read64 (wordAddress frame lane))
      (fun lane => (stateLane (keccakF (beforeFinalPermutation message)) lane).toBitVec) 4
      (fun lane inside => by
        have bound : lane < 25 := by omega
        have known := congrArg (fun state => (stateLane state lane).toBitVec) entry.state
        simpa only [stackLanes, stateLane_ofLanes _ bound, readWord, UInt64.toBitVec_ofBitVec] using known)
    rw [same]
    exact write_squeezed _ _ _
  · intro p outside digestOutside
    rw [mem, entry.stack, entry.output, writeWords_outside _ _ _ _ _ digestOutside]
    exact entry.outside p outside

end Crypto.Keccak256.RISCV64
