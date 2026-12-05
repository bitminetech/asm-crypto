import Proofs.BlsFp12CyclotomicSquare.X86ShortBounds

namespace Crypto.BlsFp12CyclotomicSquare.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp12Conjugate (slice)

set_option maxRecDepth 20000

theorem pool_rhs (s : Cpu) :
    shortPool s = ⟨s.rip + BitVec.ofInt 64 32016, 48⟩ := by
  change (⟨s.rip + BitVec.ofInt 64 x86MulDelta + 58848#64 + 0#64, 48⟩ : Region) = _
  rw [BitVec.add_zero]
  rw [show 58848#64 = BitVec.ofNat 64 58848 from rfl, ← BitVec.ofInt_natCast,
    BitVec.add_assoc, ← BitVec.ofInt_add]
  rw [show x86MulDelta + ((58848 : Nat) : Int) = 32016 by decide +kernel]

end Crypto.BlsFp12CyclotomicSquare.X86_64
