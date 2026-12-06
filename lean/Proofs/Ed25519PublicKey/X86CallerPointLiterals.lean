import Proofs.Ed25519PublicKey.X86CallerPointLoopReference
import Proofs.Ed25519PublicKey.RISCV64BasePointImage

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (basePointImage)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64 (byteView byteView_read64)

def BasePointLoaded (s : Cpu) (p : Val) : Prop :=
  ∀ j < 128, s.mem.read (p + BitVec.ofNat 64 j) = basePointImage[j]!

private theorem baseLiteral_field (s : Cpu) (p : Val) :
    fieldAt s p = Crypto.Ed25519.PublicKey.RISCV64.fieldAt
      (⟨0#64, Vector.replicate 32 0#64, byteView s.mem⟩ : Crypto.RISCV64.CPU) p := by
  unfold fieldAt Crypto.X25519.Add.X86_64.memoryWords Crypto.Ed25519.PublicKey.RISCV64.fieldAt
    Crypto.X25519.Add.RISCV64.memoryWords
  rw [byteView_read64, byteView_read64, byteView_read64, byteView_read64]

theorem baseLiteral_value {s : Cpu} {p : Val} (image : BasePointLoaded s p) :
    pointAt s p = linkedBasePoint := by
  let memory : Crypto.RISCV64.CPU := ⟨0#64, Vector.replicate 32 0#64, byteView s.mem⟩
  have result := Crypto.Ed25519.PublicKey.RISCV64.basePointLoaded_words memory p image
  change (⟨fieldAt s p, fieldAt s (p + 32#64), fieldAt s (p + 64#64), fieldAt s (p + 96#64)⟩ : PointWords) = _
  rw [baseLiteral_field, baseLiteral_field, baseLiteral_field, baseLiteral_field]
  exact result

theorem BasePointLoaded.follow {windows root auth s t p} (image : BasePointLoaded s p)
    (readonly : ∀ j < 128, ¬auth.writable (p + BitVec.ofNat 64 j))
    (path : LinkedPath windows root auth s t) : BasePointLoaded t p := by
  obtain ⟨_, trace⟩ := path
  intro j fit
  rw [trace.keepsReadOnly _ (readonly j fit)]
  exact image j fit

end Crypto.Ed25519.PublicKey.X86_64
