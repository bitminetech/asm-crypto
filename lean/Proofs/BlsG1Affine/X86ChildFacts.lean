import Proofs.BlsG1Affine.X86OperandBounds
import Proofs.BlsFp2Inverse.X86Memory

namespace Crypto.BlsG1Affine.X86_64

variable [FeatureProfile]

open X86
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)

structure ChildResult {base : Val} (c : Invocation base) (s t : Cpu) (site : Site)
    (trace : List Event) : Prop where
  path : Path c.cpu c.authority s trace t
  context : Context c.cpu t
  step : Step (read (layout c.cpu)) site s.mem t.mem
  outside : ∀ p, ¬(layout c.cpu).child.Contains p →
    ¬(site.output.area (layout c.cpu)).Contains p →
    (byteView t.mem).cells p = (byteView s.mem).cells p
  returns : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  kept : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : t.ms = none

theorem read_agree {l : Layout} (valid : l.Valid) {s t : Cpu} {a : Operand}
    (same : ∀ p, (a.area l).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p) :
    read l t.mem a = read l s.mem a := by
  unfold read
  rw [limbs_view, limbs_view]
  exact congrArg Crypto.BlsFpNeg.Words.value
    (Crypto.BlsFp12Conjugate.words_agree _ _ (a.valid valid) same)

theorem preserved_read {l : Layout} (valid : l.Valid) {s t : Cpu} {a output : Operand}
    (apart : output ≠ a)
    (frame : ∀ p, ¬l.child.Contains p → ¬(output.area l).Contains p →
      (byteView t.mem).cells p = (byteView s.mem).cells p) :
    read l t.mem a = read l s.mem a :=
  read_agree valid (fun p held =>
    frame p (a.outsideChild valid held) (fun hit => Operand.disjoint valid apart p ⟨hit, held⟩))

end Crypto.BlsG1Affine.X86_64
