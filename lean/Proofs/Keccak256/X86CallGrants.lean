import Proofs.Keccak256.X86ExitGrants

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Hash.Keccak (RATE_256 ROUNDS)

private theorem run_append (a b : List Instr) (cpu : Cpu) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

set_option maxRecDepth 8192 in
theorem call_granted {base : Val} {code : List Instr} (identified : roundCode = some code)
    (authority : Authority) (s : Cpu) (message : Crypto.Reference.ByteList)
    (entry : CallEntry base s message)
    (offset : AllowedData authority ⟨false, s.regs.get .rdi + 8#64, 8⟩)
    (count : AllowedData authority ⟨false, s.regs.get .rdi + 16#64, 8⟩)
    (payloadWords : ReadWords authority (payloadStart s message) (message.bytes.size / 8))
    (payloadBytes : ReadBytes authority (payloadStart s message) message.bytes.size)
    (read : ReadWords authority (frameBase s) 62) (write : WriteWords authority (frameBase s) 62)
    (scratchRead : ReadBytes authority (frameBase s + 200#64) 136)
    (scratchWrite : WriteBytes authority (frameBase s + 200#64) 136)
    (scratchWords : ReadWords authority (frameBase s + 200#64) 17)
    (scratchZero : WriteWords authority (frameBase s + 200#64) 17)
    (constants : ReadWords authority (base + 0x700#64) ROUNDS)
    (digest : WriteWords authority (s.regs.get .rsi) 4)
    (apart : ∀ i < 496, 32 ≤ (frameBase s + BitVec.ofNat 64 i - s.regs.get .rsi).toNat) :
    DataGranted authority (callCode code message.bytes) s := by
  let blocks := message.bytes.size / RATE_256
  let rem := message.bytes.size % RATE_256
  let started := runRoundCode initializeCode s
  let waiting := runRoundCode (fullBlocksCode code blocks) started
  let finished := runRoundCode (finalBlockCode code rem) waiting
  obtain ⟨head, _, _, _⟩ := initialize_call s message entry
  obtain ⟨rest, _, _⟩ := run_full_blocks identified started message.bytes entry.fits head blocks (Nat.le_refl _)
  obtain ⟨_, live, _, stack, dest, _, _, _, _⟩ := run_final identified waiting message.bytes rest
  have first := initialization_granted authority s message entry (fun i h => write i (by omega)) offset count
  have loops := full_blocks_granted identified authority started message.bytes entry.fits head payloadWords
    read write constants blocks (Nat.le_refl _)
  have tail := final_granted identified authority waiting message.bytes rest payloadBytes read write
    scratchRead scratchWrite scratchWords scratchZero constants
  have digestPtr : finished.mem.readSize .q (wordAddress (finished.regs.get .rsp) 53) = s.regs.get .rsi := by
    rw [stack]
    exact dest
  have separated (i : Fin 4) (j : Fin 8) : 32 ≤ (wordAddress (finished.regs.get .rsp) i.val +
      BitVec.ofNat 64 j.val - finished.mem.readSize .q (wordAddress (finished.regs.get .rsp) 53)).toNat := by
    rw [digestPtr, stack, wordAddress_byte]
    exact apart _ (by have := i.isLt; have := j.isLt; omega)
  have exit := exit_granted authority finished live separated (stack.symm ▸ read) (digestPtr.symm ▸ digest)
  simp only [callCode, data_granted_append, run_append]
  exact ⟨⟨⟨first, loops⟩, tail⟩, exit⟩

end Crypto.Keccak256.X86_64
