import Proofs.SHA512Block.X86SeedDecode

namespace Crypto.SHA512Block.X86_64

open X86

open Crypto.SHA512SeedImage.X86_64 in
theorem wrapper_widths : [entry, update, final].all (fun routine => routine.all
    (fun bytes => (seedDecode bytes).any (fun i => i.len == bytes.size))) = true := by decide +kernel

open Crypto.SHA512SeedImage.X86_64 in
theorem wrapper_calls :
    seedInstructionAt entry 26 = some ⟨.call (.rel 49#64), 5⟩ ∧
    seedInstructionAt entry 37 = some ⟨.call (.rel 134#64), 5⟩ ∧
    seedInstructionAt entry 48 = some ⟨.call (.rel 347#64), 5⟩ ∧
    seedInstructionAt final 151 = some ⟨.call (.rel 116#64), 5⟩ := by decide +kernel

end Crypto.SHA512Block.X86_64
