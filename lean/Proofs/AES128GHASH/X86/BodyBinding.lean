import Proofs.AES128GHASH.X86.Decoding
import Proofs.AES128GHASH.X86.Projection

open AES128GHASH.Image

namespace AES128GHASH.X86_64

theorem linked_body_decodes :
    ((x86_64.filter fun (off, _) => 0x87 ≤ off && off < 0xc9).map Prod.snd).mapM x86DecodeGhash =
      some (bodyInstructions.map BodyInstruction.encoded) := by
  decide +kernel

#print axioms linked_body_decodes
end AES128GHASH.X86_64
