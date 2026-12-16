import Proofs.BlsG2MulNegX.X86Resources

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4100000

namespace Crypto.BlsG2MulNegX.X86_64
variable [BlsG2Double.X86_64.FeatureProfile]
open X86 Crypto.Baseline
open Crypto.BlsG2Double (pointRegion)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)
open Crypto.BlsFp12Conjugate (words_agree)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)

open Crypto.BlsG2Mul (Holds)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
abbrev Trace := List Event
variable {base : Val} {c : Invocation base} {s t : Cpu}

structure Current (c : Invocation base) (s : Cpu) : Prop where
  live : s.ms = none
  outside : ∀ p, ¬(scopeAt base c.cpu).exclusive p → (byteView s.mem).cells p = (byteView c.cpu.mem).cells p

theorem current (c : Invocation base) : Current c c.cpu := ⟨c.live,fun _ _ => rfl⟩

theorem Current.advance (h : Current c s) (live : t.ms = none)
    (frame : ∀ p, ¬(scopeAt base c.cpu).exclusive p → (byteView t.mem).cells p = (byteView s.mem).cells p) :
    Current c t := ⟨live,fun p hp => (frame p hp).trans (h.outside p hp)⟩

theorem Current.images (h : Current c s) (r : FullImage) : loaded r.bytes (r.addr c.cpu) s := by
  intro i hi
  have hit := caller_region_contains_offset _ (c.codeExtent r) _ hi
  have same := h.outside _ (by rintro ⟨j,x⟩; exact c.separate j r _ ⟨x,hit⟩)
  exact (congrArg UInt8.ofBitVec (byte_from_cells same)).trans (c.code r i hi)

theorem Current.code (h : Current c s) : loaded instructions base s := by
  rw [← c.pc]
  exact h.images .wrapper

theorem Invocation.access (d : Invocation base) : CodeAuthority instructions base d.authority := by
  have access : CodeAuthority instructions d.cpu.rip d.authority := d.codeRights .wrapper
  rw [d.pc] at access
  exact access

theorem Path.wrapper {e : Trace} (h : LinkedReplay (family base) c.authority s e t) :
    Path c.cpu c.authority s e t := by
  apply Path.localRun
  rw [c.pc]
  exact h

theorem Current.preserved (h : Current c s) (i : Input) (p : Val) (hit : (source base c.cpu i).Contains p) :
    (byteView s.mem).cells p = (byteView c.cpu.mem).cells p :=
  h.outside p (by rintro ⟨j,x⟩; exact c.immutable j i _ ⟨x,hit⟩)

theorem Current.context (h : Current c s) :
    BlsG2Add.X86_64.Context (BlsG2Mul.Standard.X86_64.addBase (mulBase base)) s := by
  have unchanged (op : BlsFp2MulStandard.Operation) (p : Val) (hit : (arithmeticPool base op).Contains p) :=
    h.preserved (.arithmetic op) p hit
  refine ⟨?_, ?_, ?_⟩
  · change readWords (byteView s.mem) (poolRegion base).base = _
    rw [← c.modulusMatches]
    apply words_agree _ _
    · have fit := (c.sourceValid (.arithmetic .multiply))
      change (poolRegion base).base.toNat + 56 ≤ 2^64 at fit
      change (poolRegion base).base.toNat + 48 ≤ 2^64
      omega
    · intro p inside
      apply unchanged .multiply
      change (poolRegion base).base.toNat ≤ p.toNat ∧ p.toNat < (poolRegion base).base.toNat + 48 at inside
      change (poolRegion base).base.toNat ≤ p.toNat ∧ p.toNat < (poolRegion base).base.toNat + 56
      exact ⟨inside.1, by have := inside.2; omega⟩
  · intro op
    change readWords (byteView s.mem) (arithmeticPool base op).base = _
    rw [← c.arithmeticModulus op]
    apply words_agree _ _
    · cases op
      · exact c.sourceValid (.arithmetic .add)
      · exact c.sourceValid (.arithmetic .subtract)
      · have fit := c.sourceValid (.arithmetic .multiply)
        change (arithmeticPool base .multiply).base.toNat + 56 ≤ 2^64 at fit
        change (arithmeticPool base .multiply).base.toNat + 48 ≤ 2^64
        omega
    · intro p inside
      apply unchanged op p
      cases op
      · exact inside
      · exact inside
      · have fit : p.toNat < (arithmeticPool base .multiply).base.toNat + 48 := inside.2
        exact ⟨inside.1, by change _ < (arithmeticPool base .multiply).base.toNat + 56; omega⟩
  · change s.mem.readSize .q ((poolRegion base).base+48#64) = _
    rw [← c.inverseMatches, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact unchanged .multiply _ (caller_region_contains_offset _ (c.sourceValid (.arithmetic .multiply)) _ (by change 48 + j.val < 56; have := j.isLt; omega))


theorem Current.one (h : Current c s) :
    (readWords (byteView s.mem) (oneRegion base).base).value = 2^384 % BlsFpNeg.modulus := by
  rw [← c.oneMatches]
  apply congrArg BlsFpNeg.Words.value
  apply words_agree _ _ (c.sourceValid .one)
  intro p hit
  exact h.preserved .one p hit

theorem Current.neg_modulus (h : Current c s) :
    BlsFpNeg.X86_64.memoryWords s (negPool base).base = BlsFpNeg.modulusWords := by
  rw [← c.negModulus]
  simp only [BlsFpNeg.X86_64.memoryWords,byteView_read64]
  exact words_agree _ _ (c.sourceValid .negModulus) (h.preserved .negModulus)

theorem Current.scalar (h : Current c s) :
    (Crypto.P256.ModMul.X86_64.readLimbs s.mem (parameter base)).value = EthLib.Cryptography.Bls.blsX := by
  rw [← c.parameterMatches]
  have word (k : Nat) (hk : k + 8 ≤ 32) :
      (byteView s.mem).read64 (parameter base + BitVec.ofNat 64 k) =
      (byteView c.cpu.mem).read64 (parameter base + BitVec.ofNat 64 k) := by
    apply read64_eq_of_cells
    intro j
    apply h.preserved .scalar
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.sourceValid .scalar) _ (by change k + j.val < 32; omega)
  have a := word 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at a
  simp only [Crypto.P256.ModMul.X86_64.readLimbs, Crypto.P256.ModAdd.ARM64.readLimbs,byteView_read64]
  rw [a]
  have b : (byteView s.mem).read64 (parameter base+8#64) = _ := word 8 (by decide)
  have d : (byteView s.mem).read64 (parameter base+16#64) = _ := word 16 (by decide)
  have e : (byteView s.mem).read64 (parameter base+24#64) = _ := word 24 (by decide)
  rw [b,d,e]

#print axioms Current.context
#print axioms Current.scalar
end Crypto.BlsG2MulNegX.X86_64
