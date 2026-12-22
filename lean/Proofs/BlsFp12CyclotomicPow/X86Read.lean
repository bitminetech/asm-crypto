import Proofs.X86_64.Memory64
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)

theorem read64_agree (m n : Mem) (p : Val)
    (bytes : ∀ i : Fin 8, m.read (p + BitVec.ofNat 64 i.val) = n.read (p + BitVec.ofNat 64 i.val)) :
    m.readSize .q p = n.readSize .q p := by
  rw [byteView_read64, byteView_read64]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells _
  intro i
  simp only [byteView, Arm64.Memory.ofFn, bytes]

theorem byteView_cells {m n : Mem} {p : Val} (same : m.read p = n.read p) :
    (byteView m).cells p = (byteView n).cells p := by simp only [byteView, Arm64.Memory.ofFn, same]

end Crypto.BlsFp12CyclotomicPow.X86_64
