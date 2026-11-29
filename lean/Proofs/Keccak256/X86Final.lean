import Proofs.Keccak256.X86FullBlocks
import Proofs.Keccak256.X86PrepareTail

namespace Crypto.Keccak256.X86_64

open X86
open EthLib.Cryptography.Hash.Keccak
open EthLib.Base (byteAtOrZero)
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.ARM64.Imported (address_delta memoryBytes32 read8_of_cell)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)

def finalBlockCode (code : List Instr) (remaining : Nat) : List Instr :=
  blockGuard ++ tailCode remaining ++ blockCode code

private theorem run_append (a b : List Instr) (cpu : Cpu) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

private theorem scratch_offset (frame : Val) (i : Nat) :
    frame + 200#64 + BitVec.ofNat 64 i = frame + BitVec.ofNat 64 (200 + i) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]

private theorem scratch_apart {frame a : Val} (outside : 424 ≤ (a - frame).toNat) :
    136 ≤ (a - (frame + 200#64)).toNat := by
  change 136 ≤ (a - (frame + BitVec.ofNat 64 200)).toNat
  rw [copy_offset_distance _ _ 200 (by omega)]
  omega

private theorem metadata_apart {frame a : Val} (outside : 424 ≤ (a - frame).toNat) :
    16 ≤ (a - (frame + 408#64)).toNat := by
  change 16 ≤ (a - (frame + BitVec.ofNat 64 408)).toNat
  rw [copy_offset_distance _ _ 408 (by omega)]
  omega

private theorem lane_apart (frame : Val) (i : Nat) (inside : i < 25) (k : Fin 8) (offset : Nat)
    (range : 200 ≤ offset) (fits : offset ≤ 408) :
    136 ≤ (wordAddress frame i + BitVec.ofNat 64 k.val - (frame + BitVec.ofNat 64 offset)).toNat := by
  have small : 8 * i + k.val < 200 := by have := k.isLt; omega
  rw [wordAddress_byte, Crypto.ARM64.Imported.bv_add_sub_add_left, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

def finalPrepared (cpu : Cpu) (n : Nat) : Cpu := runRoundCode (tailCode n) (runRoundCode blockGuard cpu)

structure FinalStages (base frame input : Val) (cpu : Cpu) (message : ByteArray) : Prop where
  tail : TailEntry base (runRoundCode blockGuard cpu) message
  tailStack : (runRoundCode blockGuard cpu).regs.get .rsp = frame
  tailSource : (runRoundCode blockGuard cpu).regs.get .rsi = input + BitVec.ofNat 64 (RATE_256 * (message.size / RATE_256))
  block : BlockEntry base (finalPrepared cpu (message.size % RATE_256)) (finalLane message)
  blockStack : (finalPrepared cpu (message.size % RATE_256)).regs.get .rsp = frame
  blockSource : (finalPrepared cpu (message.size % RATE_256)).regs.get .rsi = frame + 200#64


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3700000 in
theorem run_final {base frame input digest : Val} {code : List Instr}
    (identified : roundCode = some code) (cpu : Cpu) (message : ByteArray)
    (entry : FullBlockEntry base frame input digest message cpu (message.size / RATE_256)) :
    let out := runRoundCode (finalBlockCode code (message.size % RATE_256)) cpu
    out.rip = base + 1727#64 ∧ out.ms = none ∧ out.flags.df = false ∧ out.regs.get .rsp = frame ∧
      out.mem.readSize .q (frame + 424#64) = digest ∧
      lanes frame out = keccakF (beforeFinalPermutation message) ∧
      (∀ p, 424 ≤ (p - frame).toNat → out.mem.read p = cpu.mem.read p) ∧
      AddressPath base cpu (finalBlockCode code (message.size % RATE_256)) ∧ FinalStages base frame input cpu message := by
  let remaining := message.size % RATE_256
  let start := RATE_256 * (message.size / RATE_256)
  have short : remaining < 136 := Nat.mod_lt _ (by decide)
  have divided : start + remaining = message.size := Nat.div_add_mod _ _
  have count : cpu.mem.readSize .q (frame + 408#64) = BitVec.ofNat 64 remaining := by
    rw [entry.count]
    congr 1
    omega
  have natSize : (cpu.mem.readSize .q (cpu.regs.get .rsp + 408#64)).toNat = remaining := by
    rw [entry.stack, count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let checked := runRoundCode blockGuard cpu
  have branch := block_guard_effect base cpu entry.live entry.pc entry.guardTarget
  dsimp only at branch
  rw [natSize, if_neg (by omega : ¬136 ≤ remaining)] at branch
  have stack : checked.regs.get .rsp = frame := by
    rw [show checked = _ from branch]
    simp (config := { decide := true }) [guarded, Regs.get_set_ne, entry.stack]
  have memory : checked.mem = cpu.mem := by rw [show checked = _ from branch]; rfl
  have source : checked.regs.get .rsi = input + BitVec.ofNat 64 start := by
    rw [show checked = _ from branch]
    simp [guarded, entry.stack, entry.pointer, start]
  have atInput (i : Nat) : checked.regs.get .rsi + BitVec.ofNat 64 i = input + BitVec.ofNat 64 (start + i) := by
    rw [source, BitVec.add_assoc, ← BitVec.ofNat_add]
  have ready : TailEntry base checked message := by
    refine ⟨?_, ?_, ?_, by rw [stack, memory, count], ?_, ?_⟩
    · rw [show checked = _ from branch]; rfl
    · rw [show checked = _ from branch]; exact entry.live
    · rw [show checked = _ from branch]; exact entry.direction
    · intro i fit
      rw [memory, atInput]
      exact entry.bytes _ (by omega)
    · intro i fit
      rw [stack, atInput]
      exact scratch_apart (Nat.le_trans (by decide) (entry.separated _ (by omega)))
  let padded := runRoundCode (tailCode remaining) checked
  obtain ⟨tail, tailPath, _⟩ := prepare_tail checked message ready
  have padStack : padded.regs.get .rsp = frame := tail.stack.trans stack
  have padSource : padded.regs.get .rsi = frame + 200#64 := tail.source.trans (congrArg (· + 200#64) stack)
  have keep (p : Val) (outside : 424 ≤ (p - frame).toNat) : padded.mem.read p = cpu.mem.read p := by
    rw [← memory]
    apply tail.exterior
    · rw [stack]; exact scratch_apart outside
    · rw [stack]; exact metadata_apart outside
  have block : BlockEntry base padded (finalLane message) := by
    refine ⟨tail.pc, tail.live, entry.absorbTarget, entry.roundTarget, entry.loopTarget, ?_, ?_, ?_, ?_⟩
    · rw [tail.source]; exact tail.words
    · intro i inside k
      rw [padStack, padSource, wordAddress_byte, scratch_offset, address_delta, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := k.isLt; omega)]
      omega
    · intro i
      rw [← entry.table i]
      exact same_word_bytes fun k => keep _ (Nat.le_trans (by decide) (entry.tableOutside i k))
    · rw [padStack]
      exact fun i k => Nat.le_trans (by decide) (entry.tableOutside i k)
  let out := runRoundCode (blockCode code) padded
  obtain ⟨proof, blockPath, _⟩ := run_block identified padded (finalLane message) block
  have guardPath : AddressPath base cpu blockGuard := fragment_path guard_fragment entry.pc ready.live
  have path : AddressPath base cpu (finalBlockCode code remaining) := by
    unfold finalBlockCode
    refine (guardPath.append tailPath).append ?_
    rw [run_append]
    exact blockPath
  have exterior (p : Val) (outside : 424 ≤ (p - frame).toNat) : out.mem.read p = cpu.mem.read p :=
    (proof.outside p (by rw [padStack]; omega)).trans (keep p outside)
  have prior : lanes frame padded = lanes frame cpu := by
    apply stateLane_ext
    intro i hi
    simp only [lanes, stateLane_ofLanes _ hi, readWord]
    apply congrArg UInt64.ofBitVec
    apply same_word_bytes
    intro k
    rw [← memory]
    apply tail.exterior <;> rw [stack]
    · exact lane_apart frame i hi k 200 (by decide) (by decide)
    · exact Nat.le_trans (by decide) (lane_apart frame i hi k 408 (by decide) (by decide))
  simp only [finalBlockCode, run_append]
  change out.rip = _ ∧ _
  refine ⟨?_, proof.live, proof.df.trans tail.df, proof.stack.trans padStack, ?_, ?_, exterior, path,
    ⟨ready, stack, source, block, padStack, padSource⟩⟩
  · rw [proof.pc, tail.stack, tail.last, if_neg (by decide : (1#64 : Val) ≠ 0#64)]
    rfl
  · rw [← entry.output]
    exact same_word_bytes (address := wordAddress frame 53) fun k =>
      exterior _ (by rw [wordAddress_distance _ (by decide)]; omega)
  · rw [← padStack, proof.state, padStack, prior, entry.working, absorb_final_words]

end Crypto.Keccak256.X86_64
