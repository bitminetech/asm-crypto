import Proofs.BlsG1Compress.X86ADXCall

namespace Crypto.BlsG1Compress.X86_64.ADX

local instance AffineMemoryADXProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨true⟩

set_option maxRecDepth 20000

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
    (run : LinkedReplay (linked base (affineEntry c.cpu)) c.authority c.cpu events t) : Readonly base c.cpu t := by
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
      change (stack c.cpu - 1384#64).toNat + 1384 > p.toNat at high
      have endFrame := Crypto.HMACSHA256.frame_base_end (stack c.cpu) 1384 c.stackAvailable
      change (stack c.cpu - 1384#64).toNat + 1384 = (stack c.cpu).toNat at endFrame
      omega

theorem limbs_agree {s t : Mem} (p : Val) (valid : (⟨p, 48⟩ : Region).Valid)
    (keep : ∀ a, (⟨p, 48⟩ : Region).Contains a → s.read a = t.read a) : readLimbs s p = readLimbs t p := by
  rw [limbs_view, limbs_view]
  apply Crypto.BlsFp2Mul.read_field_agree _ valid
  intro a held
  exact congrArg (fun word => some (none, word)) (keep a held)

theorem input_limbs {base : Val} (c : Invocation base) {s : Cpu} (ctx : Readonly base c.cpu s)
    (off : Nat) (fits : off + 48 ≤ 144) :
    readLimbs s.mem ((input c.cpu).base + BitVec.ofNat 64 off) =
      readLimbs c.cpu.mem ((input c.cpu).base + BitVec.ofNat 64 off) := by
  apply limbs_agree _ (regionSlice_valid _ _ _ c.validInput fits)
  intro p held
  exact ctx.input p (regionSlice_inside _ _ _ c.validInput fits p held)

theorem affine_point {base : Val} (c : Invocation base) {s : Cpu} (ctx : Readonly base c.cpu s)
    (src : s.regs.get .rdi = (input c.cpu).base) : Crypto.BlsG1Affine.X86_64.inputPoint s = point c.cpu := by
  have x := input_limbs c ctx 0 (by decide)
  have y := input_limbs c ctx 48 (by decide)
  have z := input_limbs c ctx 96 (by decide)
  change readLimbs s.mem ((input c.cpu).base + 0#64) = _ at x
  simp only [BitVec.add_zero] at x
  change Crypto.BlsG1Neg.Point.mk (readLimbs s.mem (s.regs.get .rdi + 0#64)).bytes
    (readLimbs s.mem (s.regs.get .rdi + 48#64)).bytes (readLimbs s.mem (s.regs.get .rdi + 96#64)).bytes = _
  rw [BitVec.add_zero, src, x, y, z]
  rfl

theorem constants_stable {base : Val} (c : Invocation base) {s : Cpu} (ctx : Readonly base c.cpu s)
    (entry : (affineEntry c.cpu).rip = Callee.affine.base base) : AffineConstants base s := by
  have addr : Crypto.BlsG1Affine.X86_64.inverseBase (affineEntry c.cpu) = inverseAddress base := by
    unfold Crypto.BlsG1Affine.X86_64.inverseBase inverseAddress
    rw [entry]
  have known := c.affineConstants
  have ex := limbs_agree (exponentArea base).base known.exponentValid (fun p h =>
    ctx.constants p (.inl (.inl (by simpa only [addr] using h))))
  have one := limbs_agree (oneArea base).base known.oneValid (fun p h =>
    ctx.constants p (.inl (.inr (.inl (by simpa only [addr] using h)))))
  have modValid : (⟨(modulusArea base).base, 48⟩ : Region).Valid := by
    have h := known.modulusValid
    change (modulusArea base).base.toNat + 56 ≤ 2^64 at h
    change (modulusArea base).base.toNat + 48 ≤ 2^64
    omega
  have mod := limbs_agree (modulusArea base).base modValid (fun p h => by
    apply ctx.constants p ∘ Or.inl ∘ Or.inr ∘ Or.inr
    rw [addr]
    have upper := h.2
    change p.toNat < (modulusArea base).base.toNat + 48 at upper
    exact ⟨h.1, by change p.toNat < (modulusArea base).base.toNat + 56; omega⟩)
  have inv : s.mem.readSize .q ((modulusArea base).base + 48#64) =
      c.cpu.mem.readSize .q ((modulusArea base).base + 48#64) := by
    apply Mem.readN_congr _ _ _ 8
    intro i fits
    apply ctx.constants _ ∘ Or.inl ∘ Or.inr ∘ Or.inr
    rw [addr, BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ known.modulusValid _ (by change 48 + i < 56; omega)
  exact ⟨known.exponentValid, known.exponentAligned, known.oneValid, known.modulusValid, known.modulusAligned,
    (congrArg Crypto.BlsFpNeg.Words.value ex).trans known.exponentValue,
    (congrArg Crypto.BlsFpNeg.Words.value one).trans known.oneValue,
    mod.trans known.modulusValue, inv.trans known.inverseValue⟩

end Crypto.BlsG1Compress.X86_64.ADX
