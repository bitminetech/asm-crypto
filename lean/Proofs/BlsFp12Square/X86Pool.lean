import Proofs.BlsFp12Square.X86Operands
import Proofs.BlsFp6Add.X86Outer
import Proofs.BlsFp6Sub.X86Outer
import Proofs.BlsFp6MulV.X86Boundary

namespace Crypto.BlsFp12Square.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp12Conjugate (slice)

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

def shortPool (s : Cpu) := slice (pool s) 0 48

private theorem pool_rhs (s : Cpu) :
    shortPool s = ⟨s.rip + BitVec.ofInt 64 29120, 48⟩ := by
  change (⟨s.rip + BitVec.ofInt 64 x86MulDelta + BitVec.ofInt 64 BlsFp6Mul.x86MulDelta + 58848#64 + 0#64, 48⟩ : Region) = _
  rw [BitVec.add_zero]
  rw [reloc2]
  rw [show x86MulDelta + (BlsFp6Mul.x86MulDelta + ((58848 : Nat) : Int)) = 29120 by decide +kernel]

theorem add_pool {outer s : Cpu} (pc : s.rip = (anchor outer .add).rip) :
    BlsFp6Add.X86_64.constants s = shortPool outer := by
  rw [pool_rhs]
  change (⟨s.rip + BitVec.ofInt 64 BlsFp6Add.x86ReferenceDelta +
    BitVec.ofInt 64 BlsFp2Add.x86ReferenceDelta + BitVec.ofNat 64 BlsFpAdd.x86ModulusOffset, 48⟩ : Region) = _
  have atEntry : s.rip = outer.rip + BitVec.ofInt 64 x86AddDelta := pc
  rw [atEntry, reloc3]
  rw [show x86AddDelta + (BlsFp6Add.x86ReferenceDelta +
    (BlsFp2Add.x86ReferenceDelta + BlsFpAdd.x86ModulusOffset)) = 29120 by decide +kernel]

theorem subtract_pool {outer s : Cpu} (pc : s.rip = (anchor outer .subtract).rip) :
    BlsFp6Sub.X86_64.constants s = shortPool outer := by
  rw [pool_rhs]
  change (⟨s.rip + BitVec.ofInt 64 BlsFp6Sub.x86ReferenceDelta +
    BitVec.ofInt 64 BlsFp2Sub.x86ReferenceDelta + BitVec.ofNat 64 BlsFpSub.x86ModulusOffset, 48⟩ : Region) = _
  have atEntry : s.rip = outer.rip + BitVec.ofInt 64 x86SubDelta := pc
  rw [atEntry, reloc3]
  rw [show x86SubDelta + (BlsFp6Sub.x86ReferenceDelta +
    (BlsFp2Sub.x86ReferenceDelta + BlsFpSub.x86ModulusOffset)) = 29120 by decide +kernel]

theorem rotate_pool {outer s : Cpu} (pc : s.rip = (anchor outer .rotate).rip) :
    BlsFp6MulV.X86_64.pool s = shortPool outer := by
  rw [pool_rhs]
  change (⟨s.rip + BitVec.ofInt 64 BlsFp6MulV.x86CalleeDelta +
    BitVec.ofInt 64 (BlsFp2MulNr.x86SubDelta + BlsFpSub.x86ModulusOffset), 48⟩ : Region) = _
  have atEntry : s.rip = outer.rip + BitVec.ofInt 64 x86RotateDelta := pc
  rw [atEntry, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
  rw [show x86RotateDelta + (BlsFp6MulV.x86CalleeDelta +
    (BlsFp2MulNr.x86SubDelta + BlsFpSub.x86ModulusOffset)) = 29120 by decide +kernel]

end Crypto.BlsFp12Square.X86_64
