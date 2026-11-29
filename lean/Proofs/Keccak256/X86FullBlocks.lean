import Proofs.Keccak256.X86Block

namespace Crypto.Keccak256.X86_64

open X86
open EthLib.Cryptography.Hash.Keccak
open EthLib.Base (byteAtOrZero)
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def fullBlockCode (roundBody : List Instr) : List Instr := blockGuard ++ blockCode roundBody

structure FullBlockEntry (base frame input digest : Val) (message : ByteArray) (cpu : Cpu) (index : Nat) : Prop where
  pc : cpu.rip = base + 77#64
  live : cpu.ms = none
  direction : cpu.flags.df = false
  stack : cpu.regs.get .rsp = frame
  pointer : cpu.mem.readSize .q (frame + 400#64) = input + BitVec.ofNat 64 (RATE_256 * index)
  count : cpu.mem.readSize .q (frame + 408#64) = BitVec.ofNat 64 (message.size - RATE_256 * index)
  last : cpu.mem.readSize .q (frame + 416#64) = 0#64
  output : cpu.mem.readSize .q (frame + 424#64) = digest
  bytes : ∀ i < message.size, cpu.mem.read (input + BitVec.ofNat 64 i) = (byteAtOrZero message i).toBitVec
  separated : ∀ i < message.size, 432 ≤ (input + BitVec.ofNat 64 i - frame).toNat
  table : ∀ i : Fin ROUNDS, cpu.mem.readSize .q (wordAddress (base + 0x700#64) i.val) = RC[i].toBitVec
  tableOutside : ∀ i : Fin ROUNDS, ∀ k : Fin 8,
    432 ≤ (wordAddress (base + 0x700#64) i.val + BitVec.ofNat 64 k.val - frame).toNat
  working : lanes frame cpu = afterBlocks message index
  guardTarget : canonical (base + 189#64) = true
  absorbTarget : canonical (base + 0xbf#64) = true
  loopTarget : canonical (base + 77#64) = true
  roundTarget : canonical (base + 0xf5#64) = true

theorem same_word_bytes {before after : Mem} {address : Val}
    (bytes : ∀ k : Fin 8, after.read (address + BitVec.ofNat 64 k.val) =
      before.read (address + BitVec.ofNat 64 k.val)) :
    after.readSize .q address = before.readSize .q address := by
  rw [byteView_read64, byteView_read64]
  exact read64_eq_of_cells _ (fun k => congrArg (some ∘ Prod.mk none) (bytes k))

private theorem run_append (a b : List Instr) (cpu : Cpu) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 17000000 in
theorem guard_fragment : checkFragment 77 blockGuard = true := by decide +kernel

structure FullBlockReady (base frame input : Val) (message : ByteArray) (cpu : Cpu) (index : Nat) : Prop where
  entry : BlockEntry base (runRoundCode blockGuard cpu)
    (fun i => Internal.laneAt message (RATE_256 * index + 8 * i))
  stack : (runRoundCode blockGuard cpu).regs.get .rsp = frame
  source : (runRoundCode blockGuard cpu).regs.get .rsi = input + BitVec.ofNat 64 (RATE_256 * index)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem run_full_block {base frame input digest : Val} {code : List Instr} (identified : roundCode = some code)
    (cpu : Cpu) (message : ByteArray) (fits : message.size < 2^64)
    (index : Nat) (within : RATE_256 * (index + 1) ≤ message.size)
    (entry : FullBlockEntry base frame input digest message cpu index) :
    let out := runRoundCode (fullBlockCode code) cpu
    FullBlockEntry base frame input digest message out (index + 1) ∧
      (∀ p, 416 ≤ (p - frame).toNat → out.mem.read p = cpu.mem.read p) ∧
        AddressPath base cpu (fullBlockCode code) ∧ FullBlockReady base frame input message cpu index := by
  let start := RATE_256 * index
  let remaining := message.size - start
  have bounded : start + 136 ≤ message.size := by
    simpa [start, RATE_256, Nat.mul_succ] using within
  have full : 136 ≤ remaining := by dsimp [remaining]; omega
  have size : cpu.mem.readSize .q (cpu.regs.get .rsp + 408#64) = BitVec.ofNat 64 remaining := by
    rw [entry.stack]
    exact entry.count
  have natSize : (cpu.mem.readSize .q (cpu.regs.get .rsp + 408#64)).toNat = remaining := by
    rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [remaining]; omega)]
  let picked := runRoundCode blockGuard cpu
  have branch := block_guard_effect base cpu entry.live entry.pc entry.guardTarget
  dsimp only at branch
  rw [natSize, if_pos full] at branch
  have atAbsorb : picked.rip = base + 189#64 := by rw [show picked = _ from branch]; rfl
  have stack : picked.regs.get .rsp = frame := by
    rw [show picked = _ from branch]
    simp (config := { decide := true }) [guarded, Regs.get_set_ne, entry.stack]
  have source : picked.regs.get .rsi = input + BitVec.ofNat 64 start := by
    rw [show picked = _ from branch]
    simp [guarded, entry.stack, entry.pointer, start]
  have direction : picked.flags.df = cpu.flags.df := by rw [show picked = _ from branch]; rfl
  have live : picked.ms = none := by rw [show picked = _ from branch]; exact entry.live
  have memory : picked.mem = cpu.mem := by rw [show picked = _ from branch]; rfl
  let block (i : Nat) := Internal.laneAt message (start + 8 * i)
  have atWord (i : Nat) (k : Fin 8) : wordAddress (picked.regs.get .rsi) i + BitVec.ofNat 64 k.val =
      input + BitVec.ofNat 64 (start + 8 * i + k.val) := by
    rw [source, wordAddress, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]
  have ready : BlockEntry base picked block := by
    refine ⟨atAbsorb, live, entry.absorbTarget, entry.roundTarget, entry.loopTarget, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [byteView_read64]
      apply read_laneAt
      intro k
      rw [byteView_read, atWord, memory]
      exact entry.bytes _ (by have := k.isLt; omega)
    · intro i hi k
      rw [atWord, stack]
      exact Nat.le_trans (by decide) (entry.separated _ (by have := k.isLt; omega))
    · rw [memory]; exact entry.table
    · rw [stack]
      exact fun i k => Nat.le_trans (by decide) (entry.tableOutside i k)
  let out := runRoundCode (blockCode code) picked
  obtain ⟨result, blockPath, _⟩ := run_block identified picked block ready
  have path : AddressPath base cpu (fullBlockCode code) :=
    (fragment_path guard_fragment entry.pc live).append blockPath
  have outside (p : Val) (apart : 416 ≤ (p - frame).toNat) : out.mem.read p = cpu.mem.read p := by
    rw [← memory]
    exact result.outside p (by rwa [stack])
  have kept (word : Nat) (lower : 52 ≤ word) (fits : word < 2^61) :
      out.mem.readSize .q (wordAddress frame word) = cpu.mem.readSize .q (wordAddress frame word) :=
    same_word_bytes fun k => outside _ (by rw [wordAddress_distance _ fits]; omega)
  simp only [fullBlockCode, run_append]
  change FullBlockEntry base frame input digest message out (index + 1) ∧ _
  refine ⟨⟨?_, result.live, result.df.trans (direction.trans entry.direction), result.stack.trans stack,
    ?_, ?_, ?_, ?_, ?_, entry.separated, ?_, entry.tableOutside, ?_,
    entry.guardTarget, entry.absorbTarget, entry.loopTarget, entry.roundTarget⟩, outside, path, ⟨ready, stack, source⟩⟩
  · rw [result.pc, stack, memory, entry.last, if_pos rfl]
    rfl
  · rw [← stack, result.data, source, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
    rfl
  · rw [← stack, result.count, stack, memory, entry.count,
      show (136#64 : Val) = BitVec.ofNat 64 136 from rfl,
      BitVec.ofNat_sub_ofNat_of_le (w := 64) _ _ (by decide) full]
    congr 1
  · exact (kept 52 (by decide) (by decide)).trans entry.last
  · exact (kept 53 (by decide) (by decide)).trans entry.output
  · intro i hi
    rw [outside _ (Nat.le_trans (by decide) (entry.separated i hi))]
    exact entry.bytes i hi
  · intro i
    rw [← entry.table i]
    exact same_word_bytes (fun k => outside _ (Nat.le_trans (by decide) (entry.tableOutside i k)))
  · rw [← stack, result.state, stack, afterBlocks_succ]
    have prior : lanes frame picked = lanes frame cpu := by unfold lanes readWord; rw [memory]
    rw [prior, entry.working]
    rfl

def fullBlocksCode (roundBody : List Instr) : Nat → List Instr
  | 0 => []
  | n + 1 => fullBlocksCode roundBody n ++ fullBlockCode roundBody

theorem run_full_blocks {base frame input digest : Val} {code : List Instr} (identified : roundCode = some code)
    (cpu : Cpu) (message : ByteArray) (fits : message.size < 2^64)
    (entry : FullBlockEntry base frame input digest message cpu 0)
    (n : Nat) (within : n ≤ message.size / RATE_256) :
    let out := runRoundCode (fullBlocksCode code n) cpu
    FullBlockEntry base frame input digest message out n ∧
      (∀ p, 416 ≤ (p - frame).toNat → out.mem.read p = cpu.mem.read p) ∧
      AddressPath base cpu (fullBlocksCode code n) := by
  induction n with
  | zero => exact ⟨entry, fun _ _ => rfl, .nil cpu⟩
  | succ n ih =>
    have cap : RATE_256 * (n + 1) ≤ message.size := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by decide : 0 < RATE_256)).mp within
    obtain ⟨previous, preserved, before⟩ := ih (by omega)
    obtain ⟨next, preservedNext, after, _⟩ := run_full_block identified _ message fits n cap previous
    rw [fullBlocksCode, run_append]
    exact ⟨next, fun p external => (preservedNext p external).trans (preserved p external), before.append after⟩

end Crypto.Keccak256.X86_64
