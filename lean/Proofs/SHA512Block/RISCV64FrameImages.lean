import Proofs.SHA512Block.RISCV64WideFrame

namespace Crypto.SHA512Block.RISCV64

open Crypto.Poly1305.RISCV64 (decodeChunk callerEnter callerLeave)

set_option maxRecDepth 16384 in
theorem entryFrame_decodes :
    (Crypto.SHA512SeedImage.RISCV64.entry.take 14).mapM decodeChunk = some (callerEnter 208) ∧
      (Crypto.SHA512SeedImage.RISCV64.entry.drop (Crypto.SHA512SeedImage.RISCV64.entry.length - 15)).mapM decodeChunk = some (callerLeave 208) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem updateFrame_decodes :
    (Crypto.SHA512SeedImage.RISCV64.update.take 14).mapM decodeChunk = some (callerEnter 0) ∧
      (Crypto.SHA512SeedImage.RISCV64.update.drop (Crypto.SHA512SeedImage.RISCV64.update.length - 15)).mapM decodeChunk = some (callerLeave 0) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem finalFrame_decodes :
    (Crypto.SHA512SeedImage.RISCV64.final.take 14).mapM decodeChunk = some (callerEnter 0) ∧
      (Crypto.SHA512SeedImage.RISCV64.final.drop (Crypto.SHA512SeedImage.RISCV64.final.length - 15)).mapM decodeChunk = some (callerLeave 0) := by
  decide +kernel

end Crypto.SHA512Block.RISCV64
