import Proofs.KzgFrInverse.X86Entry
import Proofs.BlsG1Neg.X86CopyMemory

namespace Crypto.Kzg.FrInverse.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.X86_64 (copySequence CopyOutcome copy_sequence copied_words_memory)
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.ARM64 (writeWords)

abbrev copies := copySequence 4

theorem copy_sites :
    (decoded x86PowerInstructions).map (fun decoded =>
      (decoded.filter (fun p => 0x1c ≤ p.1 && p.1 < 0x54)).map Prod.snd) = some copies ∧
    (decoded x86PowerInstructions).map (fun decoded =>
      (decoded.filter (fun p => 0xe7 ≤ p.1 && p.1 < 0x11f)).map Prod.snd) = some copies := by
  decide +kernel

theorem copy_effect (s : Cpu) (live : s.ms = none) :
    CopyOutcome 4 s (execute copies s) :=
  copy_sequence 4 s live

theorem copy_memory (s : Cpu) (live : s.ms = none)
    (source : (copyRegion (s.regs.get .rcx) 4).Valid)
    (destination : (copyRegion (s.regs.get .rdx) 4).Valid)
    (separate : (copyRegion (s.regs.get .rcx) 4).Disjoint (copyRegion (s.regs.get .rdx) 4)) :
    byteView (execute copies s).mem = writeWords (byteView s.mem) (s.regs.get .rdx)
      (fun i => (byteView s.mem).read64 (s.regs.get .rcx + BitVec.ofNat 64 (8 * i))) 4 := by
  rw [(copy_effect s live).memory]
  exact copied_words_memory _ _ _ _ source destination separate

end Crypto.Kzg.FrInverse.X86_64
