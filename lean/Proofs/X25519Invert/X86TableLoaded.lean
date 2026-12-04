import Proofs.X25519Invert.X86Operands
import Proofs.X86_64.Memory64

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Poly1305.X86_64 (DataPermitted)

def exponentAddress (base : Val) : Val := base + BitVec.ofNat 64 exponentOffset

structure TableLoaded (base : Val) (m : Mem) : Prop where
  bytes : ∀ j < 32, m.read (exponentAddress base + BitVec.ofNat 64 j) = exponentBytes[j]!.toBitVec

theorem TableLoaded.limb {base : Val} {m : Mem} (table : TableLoaded base m) (n : Nat) (fits : n < 4) :
    m.readSize .q (exponentAddress base + BitVec.ofNat 64 (8 * n)) = exponentWord n := by
  let address := exponentAddress base + BitVec.ofNat 64 (8 * n)
  have bytes (j : Nat) (inside : j < 8) :
      (byteView m).read8 (address + BitVec.ofNat 64 j) = exponentBytes[8 * n + j]!.toBitVec := by
    change m.read (exponentAddress base + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 j) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact table.bytes _ (by omega)
  have b0 := bytes 0 (by decide)
  have b1 := bytes 1 (by decide)
  have b2 := bytes 2 (by decide)
  have b3 := bytes 3 (by decide)
  have b4 := bytes 4 (by decide)
  have b5 := bytes 5 (by decide)
  have b6 := bytes 6 (by decide)
  have b7 := bytes 7 (by decide)
  simp only [BitVec.add_zero] at b0 b1 b2 b3 b4 b5 b6 b7
  change m.readSize .q address = exponentWord n
  rw [byteView_read64]
  simp only [Arm64.Memory.read64, BitVec.add_zero]
  rw [b0, b1, b2, b3, b4, b5, b6, b7]
  interval_cases n <;> decide +kernel

theorem LinkedReplay.keeps_table {base : Val} {authority : Authority} {s out : Cpu} {trace : List Event}
    (path : LinkedReplay base authority s trace out) (table : TableLoaded base s.mem)
    (held : ∀ j < 32, ¬authority.writable (exponentAddress base + BitVec.ofNat 64 j)) : TableLoaded base out.mem := by
  refine ⟨fun j hj => (path.keeps_unwritable _ (held j hj)).trans (table.bytes j hj)⟩

end Crypto.X25519.Invert.X86_64
