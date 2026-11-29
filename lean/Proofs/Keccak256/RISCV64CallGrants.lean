import Proofs.Keccak256.RISCV64StageGrants
import Proofs.Keccak256.RISCV64Native

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open EthLib.Cryptography.Hash.Keccak (RATE_256 ROUNDS)

set_option maxRecDepth 8192 in
theorem decoded_call_granted {base : Addr} {code : List Op} (identified : roundCode = some code)
    (cpu : CPU) (message : Crypto.Reference.ByteList) (entry : CallEntry base cpu message)
    (offset : allowed cpu (.read (cpu.reg 10#5 + 8#64) .double) = true)
    (count : allowed cpu (.read (cpu.reg 10#5 + 16#64) .double) = true)
    (payloadWords : ReadWords cpu (payloadStart cpu message) (message.bytes.size / 8))
    (payloadBytes : ReadBytes cpu (payloadStart cpu message) message.bytes.size)
    (frameRead : ReadWords cpu (frameBase cpu) 54) (frameWrite : WriteWords cpu (frameBase cpu) 54)
    (scratchRead : ReadBytes cpu (frameBase cpu + 200#64) 136)
    (scratchWrite : WriteBytes cpu (frameBase cpu + 200#64) 136)
    (scratchWords : ReadWords cpu (frameBase cpu + 200#64) 17)
    (scratchZero : WriteWords cpu (frameBase cpu + 200#64) 17)
    (constants : ReadWords cpu (base + 0x560#64) ROUNDS)
    (digest : WriteWords cpu (cpu.reg 11#5) 4)
    (imageAlignment : base.toNat % 2 = 0)
    (executable : cpu.mem.canExec base codeBytes = true) :
    (observations (callCode code message.bytes) cpu).all (allowed cpu) = true := by
  let blocks := message.bytes.size / RATE_256
  let rem := message.bytes.size % RATE_256
  let loopStart := runRoundCode initializationCode cpu
  let waiting := runRoundCode (fullBlocksCode code blocks) loopStart
  let exit := runRoundCode (finalBlockCode code rem) waiting
  obtain ⟨start, _, _⟩ := initialize_call cpu message entry
  obtain ⟨rest, _, _⟩ := run_full_blocks identified loopStart message.bytes entry.fits start blocks (Nat.le_refl _)
  obtain ⟨ready, _, _⟩ := run_final_block identified waiting message.bytes rest
  have init := initialization_granted message entry frameWrite offset count
  have loops := full_blocks_granted identified cpu loopStart message.bytes entry.fits start
    payloadWords frameRead frameWrite constants blocks (Nat.le_refl _)
  have last := final_granted identified cpu waiting message.bytes rest payloadBytes frameRead frameWrite
    scratchRead scratchWrite scratchWords scratchZero constants
  have readFrame : ReadWords cpu (exit.reg 2#5) 54 := ready.stack.symm ▸ frameRead
  have writtenPtr : exit.mem.read64 (wordAddress (exit.reg 2#5) 53) = cpu.reg 11#5 := by
    rw [ready.stack]
    exact ready.output
  have output := return_granted cpu exit readFrame (writtenPtr.symm ▸ digest)
  dsimp only [blocks, rem, loopStart, waiting, exit] at loops last output
  have allData : (dataTrace (callCode code message.bytes) cpu).all (allowed cpu) = true := by
    simp only [callCode, dataTrace_append, runRoundCode_append, List.all_append, init, loops, last, output,
      Bool.and_self]
  obtain ⟨_, _, _, _, path⟩ := decoded_call_matches identified cpu message entry
  exact path.granted imageAlignment executable allData

end Crypto.Keccak256.RISCV64
