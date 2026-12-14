import Proofs.BlsFp12CyclotomicSquareStandard.X86ChildBounds

namespace Crypto.BlsFp12CyclotomicSquareStandard.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64 savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.BlsFp12Conjugate (words_agree slice_valid slice_inside)

structure ChildResult {base : Val} (c : Invocation base) (s t : Cpu) (site : Site)
    (trace : List Event) : Prop where
  path : Path c.cpu c.authority s trace t
  context : Context c.cpu t
  step : Step (read (layout c.cpu)) site s.mem t.mem
  outside : ∀ p, ¬(layout c.cpu).child.Contains p →
    ¬((Operand.work site.output).region (layout c.cpu)).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p
  returns : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  kept : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : t.ms = none

theorem read_agree {l : Layout} (valid : l.Valid) {s t : Cpu} {a : Operand}
    (same : ∀ p, (a.region l).Contains p →
      (byteView t.mem).cells p = (byteView s.mem).cells p) :
    read l t.mem a = read l s.mem a := by
  let low := Crypto.BlsFp12Conjugate.slice (a.region l) 0 48
  let upper := Crypto.BlsFp12Conjugate.slice (a.region l) 48 48
  have lowWords : readLimbs t.mem (a.address l) = readLimbs s.mem (a.address l) := by
    rw [limbs_view, limbs_view]
    have sameBounds : (⟨a.address l, 48⟩ : Region) = low := by
      change Region.mk _ _ = Region.mk (_ + 0#64) _
      rw [BitVec.add_zero]
      rfl
    apply words_agree _ _
    · rw [sameBounds]
      exact slice_valid _ _ _ (a.valid valid) (by change 0 + 48 ≤ 96; decide) (by decide)
    · intro p held
      rw [sameBounds] at held
      exact same p (slice_inside _ _ _ (a.valid valid) (by change 0 + 48 ≤ 96; decide) (by decide) p held)
  have highWords : readLimbs t.mem (a.address l + 48#64) = readLimbs s.mem (a.address l + 48#64) := by
    rw [limbs_view, limbs_view]
    have sameBounds : (⟨a.address l + 48#64, 48⟩ : Region) = upper := rfl
    apply words_agree _ _
    · rw [sameBounds]
      exact slice_valid _ _ _ (a.valid valid) (by change 48 + 48 ≤ 96; decide) (by decide)
    · intro p held
      rw [sameBounds] at held
      exact same p (slice_inside _ _ _ (a.valid valid) (by change 48 + 48 ≤ 96; decide) (by decide) p held)
  rw [read, read, lowWords, highWords]

theorem preserved_read {l : Layout} (valid : l.Valid) {s t : Cpu} {a : Operand} {i : Fin 11}
    (separated : Operand.work i ≠ a)
    (frame : ∀ p, ¬l.child.Contains p → ¬((Operand.work i).region l).Contains p →
      (byteView t.mem).cells p = (byteView s.mem).cells p) :
    read l t.mem a = read l s.mem a :=
  read_agree valid (fun p held =>
    frame p (a.outsideChild valid held) (fun hit => Operand.disjoint valid separated p ⟨hit, held⟩))

end Crypto.BlsFp12CyclotomicSquareStandard.X86_64
