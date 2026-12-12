import Proofs.Ed25519Hash.X86Image
import Proofs.SHA512Block.X86SeedDecode

namespace Crypto.Ed25519.Hash.X86_64

open X86
open Crypto.SHA512Block.X86_64 (seedDecode seedInstructionAt)

inductive LinkProfile where
  | unix
  | windowsBaseline
  | windowsSha

def image : LinkProfile → Array (Array UInt8)
  | .unix => unixImage
  | .windowsBaseline => windowsBaselineImage
  | .windowsSha => windowsShaImage

def shaBaseOffset : LinkProfile → Val
  | .unix => -3792#64
  | .windowsBaseline => 30640#64
  | .windowsSha => 30720#64

theorem decoded_widths (profile : LinkProfile) :
    (image profile).all (fun bytes => (seedDecode bytes).any (fun i => i.len == bytes.size)) = true := by
  cases profile <;> decide +kernel

theorem call_sites (profile : LinkProfile) :
    seedInstructionAt (image profile).toList 74 = some ⟨.call (.rel (shaBaseOffset profile + 80#64 - 79#64)), 5⟩ ∧
    seedInstructionAt (image profile).toList 90 = some ⟨.call (.rel (shaBaseOffset profile + 176#64 - 95#64)), 5⟩ ∧
    seedInstructionAt (image profile).toList 101 = some ⟨.call (.rel (shaBaseOffset profile + 176#64 - 106#64)), 5⟩ ∧
    seedInstructionAt (image profile).toList 112 = some ⟨.call (.rel (shaBaseOffset profile + 496#64 - 117#64)), 5⟩ := by
  cases profile <;> decide +kernel

end Crypto.Ed25519.Hash.X86_64
