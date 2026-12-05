import Proofs.BlsFp12MulLine.X86ShortBounds
import Proofs.BlsFp6Add.X86Outer
import Proofs.BlsFp6Sub.X86Outer
import Proofs.BlsFp6MulV.X86Boundary

namespace Crypto.BlsFp12MulLine.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp12Conjugate (slice)

set_option maxRecDepth 20000

private theorem reloc2 (base : Val) (a b : Int) (n : Nat) :
    base + BitVec.ofInt 64 a + BitVec.ofInt 64 b + BitVec.ofNat 64 n =
      base + BitVec.ofInt 64 (a + (b + n)) := by
  simp only [BitVec.add_assoc]
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add, ← BitVec.ofInt_add]

private theorem reloc3 (base : Val) (a b c : Int) (n : Nat) :
    base + BitVec.ofInt 64 a + BitVec.ofInt 64 b + BitVec.ofInt 64 c + BitVec.ofNat 64 n =
      base + BitVec.ofInt 64 (a + (b + (c + n))) := by
  simp only [BitVec.add_assoc]
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add, ← BitVec.ofInt_add, ← BitVec.ofInt_add]

theorem pool_rhs (s : Cpu) :
    shortPool s = ⟨s.rip + BitVec.ofInt 64 28864, 48⟩ := by
  change (⟨s.rip + BitVec.ofInt 64 x86Mul2Delta + 58848#64 + 0#64, 48⟩ : Region) = _
  rw [BitVec.add_zero]
  rw [show 58848#64 = BitVec.ofNat 64 58848 from rfl, ← BitVec.ofInt_natCast,
    BitVec.add_assoc, ← BitVec.ofInt_add]
  rw [show x86Mul2Delta + ((58848 : Nat) : Int) = 28864 by decide +kernel]

theorem add_pool {outer s : Cpu} (pc : s.rip = (anchor outer .add6).rip) :
    BlsFp6Add.X86_64.constants s = shortPool outer := by
  rw [pool_rhs]
  change (⟨s.rip + BitVec.ofInt 64 BlsFp6Add.x86ReferenceDelta +
    BitVec.ofInt 64 BlsFp2Add.x86ReferenceDelta + BitVec.ofNat 64 BlsFpAdd.x86ModulusOffset, 48⟩ : Region) = _
  have atEntry : s.rip = outer.rip + BitVec.ofInt 64 x86Add6Delta := pc
  rw [atEntry, reloc3]
  rw [show x86Add6Delta + (BlsFp6Add.x86ReferenceDelta +
    (BlsFp2Add.x86ReferenceDelta + BlsFpAdd.x86ModulusOffset)) = 28864 by decide +kernel]

theorem subtract_pool {outer s : Cpu} (pc : s.rip = (anchor outer .subtract6).rip) :
    BlsFp6Sub.X86_64.constants s = shortPool outer := by
  rw [pool_rhs]
  change (⟨s.rip + BitVec.ofInt 64 BlsFp6Sub.x86ReferenceDelta +
    BitVec.ofInt 64 BlsFp2Sub.x86ReferenceDelta + BitVec.ofNat 64 BlsFpSub.x86ModulusOffset, 48⟩ : Region) = _
  have atEntry : s.rip = outer.rip + BitVec.ofInt 64 x86Sub6Delta := pc
  rw [atEntry, reloc3]
  rw [show x86Sub6Delta + (BlsFp6Sub.x86ReferenceDelta +
    (BlsFp2Sub.x86ReferenceDelta + BlsFpSub.x86ModulusOffset)) = 28864 by decide +kernel]

theorem rotate_pool {outer s : Cpu} (pc : s.rip = (anchor outer .rotate6).rip) :
    BlsFp6MulV.X86_64.pool s = shortPool outer := by
  rw [pool_rhs]
  change (⟨s.rip + BitVec.ofInt 64 BlsFp6MulV.x86CalleeDelta +
    BitVec.ofInt 64 (BlsFp2MulNr.x86SubDelta + BlsFpSub.x86ModulusOffset), 48⟩ : Region) = _
  have atEntry : s.rip = outer.rip + BitVec.ofInt 64 x86Rotate6Delta := pc
  rw [atEntry, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
  rw [show x86Rotate6Delta + (BlsFp6MulV.x86CalleeDelta +
    (BlsFp2MulNr.x86SubDelta + BlsFpSub.x86ModulusOffset)) = 28864 by decide +kernel]

end Crypto.BlsFp12MulLine.X86_64
