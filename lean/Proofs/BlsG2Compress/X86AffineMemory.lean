import Proofs.BlsG2Compress.X86Call
import Proofs.BlsG2Affine.X86Paired
import Proofs.BlsFp2Inverse.X86Memory

namespace Crypto.BlsG2Compress.X86_64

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

end Crypto.BlsG2Compress.X86_64
