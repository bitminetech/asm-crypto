import Proofs.Keccak256.RISCV64ABI
import Proofs.Keccak256.RISCV64Policy

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.ARM64.Imported (memoryBytes32)
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- Lift the decoded call through the mapped machine once its operand and
fetch permissions have been discharged in the caller memory view. -/
theorem native_call_from_permissions {base : Addr} {code : List Op}
    (identified : roundCode = some code) (cpu : CPU) (message : Crypto.Reference.ByteList)
    (entry : CallEntry base cpu message)
    (image : loaded base cpu) (protectedCode : ImageReadOnly base cpu)
    (grants : (observations (callCode code message.bytes) cpu).all (allowed cpu) = true) :
    let out := runRoundCode (callCode code message.bytes) cpu
    let events := observations (callCode code message.bytes) cpu
    Execution base cpu (callCode code message.bytes) events out ∧
      runToReturn base (callCode code message.bytes).length cpu = some (out, events) ∧
      out.reg 10#5 = 0#64 ∧ out.reg 2#5 = cpu.reg 2#5 ∧
      (∀ r ∈ savedRegisters, out.reg r = cpu.reg r) ∧
      memoryBytes32 out.mem (cpu.reg 11#5) = (keccak256 message.bytes).map UInt8.toBitVec ∧
      ∀ p, FrameOutside (frameBase cpu) p → 32 ≤ (p - cpu.reg 11#5).toNat → out.mem.cells p = cpu.mem.cells p := by
  obtain ⟨_, _, _, _, path⟩ := decoded_call_matches identified cpu message entry
  have path := path.execute image protectedCode grants
  exact ⟨path, fetched_call_matches identified message entry path⟩

end Crypto.Keccak256.RISCV64
