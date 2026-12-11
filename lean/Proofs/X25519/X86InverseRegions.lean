import Proofs.X25519.X86InverseAuthority
import Proofs.X25519.X86WorkReady

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X25519.Invert.X86_64 (EntryRegions fullStack returnSlot inputRegion resultRegion)
open Crypto.HMACSHA256 (frame_base_end regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

def inverseSite : Fin 24 := 22

def inverseArea (sp : Val) : Region := ⟨sp - 208#64, 720⟩

structure InverseArea (authority : Authority) (sp : Val) : Prop where
  floor : 208 ≤ sp.toNat
  aligned : sp.toNat % 16 = 0
  valid : (inverseArea sp).Valid
  both : ∀ p, (inverseArea sp).Contains p → canonical p = true ∧ authority.readable p ∧ authority.writable p

structure InverseSlices (s : Cpu) : Prop where
  stack : fullStack (called inverseSite s) = regionSlice (inverseArea (s.regs.get .rsp)) 0 200
  link : returnSlot (called inverseSite s) = regionSlice (inverseArea (s.regs.get .rsp)) 200 8
  input : inputRegion (called inverseSite s) = regionSlice (inverseArea (s.regs.get .rsp)) 304 32
  output : resultRegion (called inverseSite s) = regionSlice (inverseArea (s.regs.get .rsp)) 688 32

theorem inverse_slices {base : Val} {s : Cpu} (effect : CallEffect base inverseSite s) :
    InverseSlices s := by
  have input := effect.pointers 0 .z2 (by rfl)
  have output := effect.pointers 1 .temp (by rfl)
  change (called inverseSite s).regs.get .rdi = s.regs.get .rsp + 96#64 at input
  change (called inverseSite s).regs.get .rsi = s.regs.get .rsp + 480#64 at output
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fullStack Crypto.HMACSHA256.stackRegion
    rw [effect.stack, BitVec.sub_sub]
    simp [regionSlice, inverseArea]
  · unfold returnSlot
    rw [effect.stack]
    unfold regionSlice inverseArea
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · unfold inputRegion
    rw [input]
    unfold regionSlice inverseArea
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · unfold resultRegion
    rw [output]
    unfold regionSlice inverseArea
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl

theorem inverse_regions {base : Val} {authority : Authority} {s : Cpu}
    (effect : CallEffect base inverseSite s) (area : InverseArea authority (s.regs.get .rsp)) :
    EntryRegions authority (called inverseSite s) ∧
      (fullStack (called inverseSite s)).Disjoint (returnSlot (called inverseSite s)) := by
  let whole := inverseArea (s.regs.get .rsp)
  have slices := inverse_slices effect
  have inside {off n : Nat} (fit : off + n ≤ whole.bytes) (p : Val)
      (hit : (regionSlice whole off n).Contains p) :=
    area.both p (regionSlice_inside whole off n area.valid fit p hit)
  have ptr := frame_base_end (s.regs.get .rsp) 8 (by have := area.floor; omega)
  have outPtr := effect.pointers 1 .temp (by rfl)
  have inPtr := effect.pointers 0 .z2 (by rfl)
  change (called inverseSite s).regs.get .rdi = s.regs.get .rsp + 96#64 at inPtr
  change (called inverseSite s).regs.get .rsi = s.regs.get .rsp + 480#64 at outPtr
  have read (p : Val) (x : canonical p = true ∧ authority.readable p ∧ authority.writable p) :
      Crypto.Poly1305.X86_64.Readable authority p := ⟨x.1, x.2.1⟩
  have write (p : Val) (x : canonical p = true ∧ authority.readable p ∧ authority.writable p) :
      Crypto.Poly1305.X86_64.Writable authority p := ⟨x.1, x.2.2⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [effect.stack]
    have floor := area.floor
    omega
  · rw [effect.stack]
    have aligned := area.aligned
    omega
  · rw [slices.link]
    exact regionSlice_valid whole _ _ area.valid (by change _ ≤ 720; decide)
  · rw [slices.input]
    exact regionSlice_valid whole _ _ area.valid (by change _ ≤ 720; decide)
  · rw [slices.output]
    exact regionSlice_valid whole _ _ area.valid (by change _ ≤ 720; decide)
  · rw [inPtr]
    change ((s.regs.get .rsp) + 96#64).toNat % 8 = 0
    rw [BitVec.toNat_add]
    simp only [show (96#64).toNat = 96 from rfl, show (480#64).toNat = 480 from rfl]
    have aligned := area.aligned
    omega
  · rw [outPtr]
    change ((s.regs.get .rsp) + 480#64).toNat % 8 = 0
    rw [BitVec.toNat_add]
    simp only [show (96#64).toNat = 96 from rfl, show (480#64).toNat = 480 from rfl]
    have aligned := area.aligned
    omega
  · rw [slices.stack, slices.input]
    exact regionSlices_disjoint whole _ _ _ _ area.valid (by decide) (by change _ ≤ 720; decide)
  · rw [slices.stack, slices.output]
    exact regionSlices_disjoint whole _ _ _ _ area.valid (by decide) (by change _ ≤ 720; decide)
  · rw [slices.input, slices.output]
    exact regionSlices_disjoint whole 304 32 688 32 area.valid (by decide) (by change _ ≤ 720; decide)
  · rw [slices.output, slices.link]
    intro p h
    exact regionSlices_disjoint whole 200 8 688 32 area.valid (by decide) (by change _ ≤ 720; decide) p h.symm
  · rw [slices.stack]
    exact fun p h => read p (inside (by change _ ≤ 720; decide) p h)
  · rw [slices.stack]
    exact fun p h => write p (inside (by change _ ≤ 720; decide) p h)
  · rw [slices.link]
    exact fun p h => read p (inside (by change _ ≤ 720; decide) p h)
  · rw [slices.input]
    exact fun p h => read p (inside (by change _ ≤ 720; decide) p h)
  · rw [slices.output]
    exact fun p h => write p (inside (by change _ ≤ 720; decide) p h)
  · rw [slices.stack, slices.link]
    exact regionSlices_disjoint whole _ _ _ _ area.valid (by decide) (by change _ ≤ 720; decide)

end Crypto.X25519.Ladder.X86_64
