import Proofs.BlsG2Compress.X86ADXCall
import Proofs.BlsG2Affine.X86Paired
import Proofs.BlsFp2Inverse.X86Memory

namespace Crypto.BlsG2Compress.X86_64.ADX

local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

structure Readonly (base : Val) (s t : Cpu) : Prop where
  input : ∀ p, (input s).Contains p → t.mem.read p = s.mem.read p
  constants : ∀ p, constantsMember base s p → t.mem.read p = s.mem.read p
  incoming : ∀ p, (incoming s).Contains p → t.mem.read p = s.mem.read p

theorem keeps_readonly {base : Val} (c : Invocation base) {t : Cpu} {events : List Event}
    (run : LinkedReplay (family base) c.authority c.cpu events t) : Readonly base c.cpu t := by
  constructor
  · intro p held
    apply run.keeps_unwritable
    intro wrote
    rcases c.permissions.write p wrote with output | frame
    · exact c.inputOutput p ⟨held, output⟩
    · exact c.stackInput p ⟨frame, held⟩
  · intro p held
    exact run.keeps_unwritable p (fun w => c.noConstantWrite p (c.permissions.write p w) held)
  · intro p held
    apply run.keeps_unwritable
    intro wrote
    rcases c.permissions.write p wrote with output | own
    · exact c.returnOutput p ⟨held, output⟩
    · have low := held.1
      have high := own.2
      change (stack c.cpu).toNat ≤ p.toNat at low
      change (stack c.cpu - 1784#64).toNat + 1784 > p.toNat at high
      have endFrame := Crypto.HMACSHA256.frame_base_end (stack c.cpu) 1784 c.stackAvailable
      change (stack c.cpu - 1784#64).toNat + 1784 = (stack c.cpu).toNat at endFrame
      omega

theorem limbs_agree {s t : Mem} (p : Val) (valid : (⟨p, 48⟩ : Region).Valid)
    (keep : ∀ a, (⟨p, 48⟩ : Region).Contains a → s.read a = t.read a) : readLimbs s p = readLimbs t p := by
  rw [limbs_view, limbs_view]
  apply Crypto.BlsFp2Mul.read_field_agree _ valid
  intro a held
  exact congrArg (fun word => some (none, word)) (keep a held)

theorem input_limbs {base : Val} (c : Invocation base) {s : Cpu} (ctx : Readonly base c.cpu s)
    (off : Nat) (fits : off + 48 ≤ 288) :
    readLimbs s.mem ((input c.cpu).base + BitVec.ofNat 64 off) =
      readLimbs c.cpu.mem ((input c.cpu).base + BitVec.ofNat 64 off) := by
  apply limbs_agree _ (regionSlice_valid _ _ _ c.validInput fits)
  intro p held
  exact ctx.input p (regionSlice_inside _ _ _ c.validInput fits p held)

theorem affine_point {base : Val} (c : Invocation base) {s : Cpu} (ctx : Readonly base c.cpu s)
    (src : s.regs.get .rdi = (input c.cpu).base) : Crypto.BlsG2Affine.X86_64.inputPoint s = point c.cpu := by
  have parts (i : Fin 3) :
      Crypto.BlsFp6Neg.readFp2 (byteView s.mem) (Crypto.BlsFp6Neg.coefficientRegion (input c.cpu).base i).base =
        Crypto.BlsFp6Neg.readFp2 (byteView c.cpu.mem) (Crypto.BlsFp6Neg.coefficientRegion (input c.cpu).base i).base := by
    apply Crypto.BlsFp6Neg.fp2_bytes_agree _ _ (Crypto.BlsFp6Neg.fp2_boundary c.validInput i)
    intro p hit
    exact congrArg (fun w => some (none,w))
      (ctx.input p (Crypto.BlsFp6Neg.coefficient_in_full c.validInput i hit))
  have value : Crypto.BlsFp6Neg.readFp6 (byteView s.mem) (input c.cpu).base =
      Crypto.BlsFp6Neg.readFp6 (byteView c.cpu.mem) (input c.cpu).base := by
    unfold Crypto.BlsFp6Neg.readFp6
    rw [funext parts]
  unfold Crypto.BlsG2Affine.X86_64.inputPoint Crypto.BlsG2Affine.X86_64.inputValue point
  rw [show (Crypto.BlsG2Affine.X86_64.layout s).inputBase = s.regs.get .rdi from rfl, src, value]

theorem constants_stable {base : Val} (c : Invocation base) {s : Cpu} (ctx : Readonly base c.cpu s) : AffineConstants base s := by
  have addr : Crypto.BlsG2Affine.X86_64.inverseBase (affineAnchor base c.cpu) = inverseAddress base := rfl
  have known := c.affineConstants
  have ex := limbs_agree (exponentArea base).base known.exponentValid (fun p h =>
    ctx.constants p (.inl (.inl (.inl (by simpa only [addr] using h)))))
  have one := limbs_agree (oneArea base).base known.oneValid (fun p h =>
    ctx.constants p (.inl (.inl (.inr (.inl (by simpa only [addr] using h))))))
  have modValid : (⟨(modulusArea base).base, 48⟩ : Region).Valid := by
    have h := known.modulusValid
    change (modulusArea base).base.toNat + 56 ≤ 2^64 at h
    change (modulusArea base).base.toNat + 48 ≤ 2^64
    omega
  have mod := limbs_agree (modulusArea base).base modValid (fun p h => by
    apply ctx.constants p ∘ Or.inl ∘ Or.inl ∘ Or.inr ∘ Or.inr ∘ Or.inl
    rw [addr]
    have upper := h.2
    change p.toNat < (modulusArea base).base.toNat + 48 at upper
    exact ⟨h.1, by change p.toNat < (modulusArea base).base.toNat + 56; omega⟩)
  have inv : s.mem.readSize .q ((modulusArea base).base + 48#64) =
      c.cpu.mem.readSize .q ((modulusArea base).base + 48#64) := by
    apply Mem.readN_congr _ _ _ 8
    intro i fits
    apply ctx.constants _ ∘ Or.inl ∘ Or.inl ∘ Or.inr ∘ Or.inr ∘ Or.inl
    rw [addr, BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ known.modulusValid _ (by change 48 + i < 56; omega)
  have stableMod (region : Region) (length : 48 ≤ region.bytes) (valid : region.Valid)
      (held : ∀ p, region.Contains p → constantsMember base c.cpu p) :
      readLimbs s.mem region.base = readLimbs c.cpu.mem region.base := by
    apply limbs_agree
    · change region.base.toNat + 48 ≤ 2^64
      have := valid
      unfold Region.Valid at this
      omega
    · intro p h
      apply ctx.constants _ ∘ held _
      exact ⟨h.1, by
        have bound := h.2
        change p.toNat < region.base.toNat + 48 at bound
        change p.toNat < region.base.toNat + region.bytes
        omega⟩
  have stableInverse (region : Region) (length : 56 ≤ region.bytes) (valid : region.Valid)
      (held : ∀ p, region.Contains p → constantsMember base c.cpu p) :
      s.mem.readSize .q (region.base + 48#64) = c.cpu.mem.readSize .q (region.base + 48#64) := by
    apply Mem.readN_congr _ _ _ 8
    intro i fits
    apply ctx.constants _ ∘ held _
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by omega)
  have addKeep (p) (h : (inverseAddArea base).Contains p) : constantsMember base c.cpu p :=
    .inl (.inl (.inr (.inr (.inr (.inl (by simpa only [addr] using h))))))
  have negKeep (p) (h : (inverseNegateArea base).Contains p) : constantsMember base c.cpu p :=
    .inl (.inl (.inr (.inr (.inr (.inr (by simpa only [addr] using h))))))
  have mulKeep (op) (p) (h : (multiplyPool base c.cpu op).Contains p) :
      constantsMember base c.cpu p := .inl (.inr (.inl ⟨op, h⟩))
  have sqKeep (op) (p) (h : (squarePool base c.cpu op).Contains p) :
      constantsMember base c.cpu p := .inl (.inr (.inr ⟨op, h⟩))
  exact {
    known with
    signModulus := (stableMod _ (by change 48 ≤ 56; decide) known.signValid
      (fun _ h => .inr (.inr (.inl h)))).trans known.signModulus
    exponentValue := (congrArg Crypto.BlsFpNeg.Words.value ex).trans known.exponentValue
    oneValue := (congrArg Crypto.BlsFpNeg.Words.value one).trans known.oneValue
    modulusValue := mod.trans known.modulusValue
    inverseValue := inv.trans known.inverseValue
    inverseAddValue := (stableMod _ (by change 48 ≤ 48; decide) known.inverseAddValid addKeep).trans known.inverseAddValue
    inverseNegateValue := (stableMod _ (by change 48 ≤ 48; decide) known.inverseNegateValid negKeep).trans known.inverseNegateValue
    multiplyModulus := fun op =>
      (stableMod _ (by cases op <;> first | change 48 ≤ 48; decide | change 48 ≤ 56; decide) (known.multiplyValid op) (mulKeep op)).trans (known.multiplyModulus op)
    multiplyInverse :=
      (stableInverse _ (by change 56 ≤ 56; decide) (known.multiplyValid .multiply) (mulKeep .multiply)).trans known.multiplyInverse
    squareModulus := fun op =>
      (stableMod _ (by cases op <;> first | change 48 ≤ 48; decide | change 48 ≤ 56; decide) (known.squareValid op) (sqKeep op)).trans (known.squareModulus op)
    squareInverse :=
      (stableInverse _ (by change 56 ≤ 56; decide) (known.squareValid .multiply) (sqKeep .multiply)).trans known.squareInverse
  }

end Crypto.BlsG2Compress.X86_64.ADX
