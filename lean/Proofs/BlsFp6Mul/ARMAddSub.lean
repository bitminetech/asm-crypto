import Proofs.BlsFp6Mul.ARMStore
import Proofs.BlsFp6Mul.ARMWordValue

namespace Crypto.BlsFp6Mul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFpNeg (Words modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.BlsFp2Add.ARM64 (offset high_outside)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

structure BinaryAccess (s : Arm64.State) (pool : Word) : Prop where
  readLeft : ∀ hi : Bool, Reads s.mem (s.readReg64 .x1 + offset hi)
  readRight : ∀ hi : Bool, Reads s.mem (s.readReg64 .x2 + offset hi)
  writeDst : ∀ hi : Bool, Writes s.mem (s.readReg64 .x0 + offset hi)
  readPool : Reads s.mem pool
  poolValue : readWords s.mem pool = modulusWords
  leftCanonical : (readFp2 s.mem (s.readReg64 .x1)).canonical
  rightCanonical : (readFp2 s.mem (s.readReg64 .x2)).canonical
  earlierLeft : ∀ i : Fin 48, 48 ≤ (s.readReg64 .x1 + 48#64 + BitVec.ofNat 64 i.val - s.readReg64 .x0).toNat
  earlierRight : ∀ i : Fin 48, 48 ≤ (s.readReg64 .x2 + 48#64 + BitVec.ofNat 64 i.val - s.readReg64 .x0).toNat
  earlierPool : ∀ i : Fin 48, 48 ≤ (pool + BitVec.ofNat 64 i.val - s.readReg64 .x0).toNat

def keepPlatform (n : Nat) : Bool := decide (18 ≤ n ∧ n ≤ 29)

private theorem lane_offset (high : Bool) : offset high = BitVec.ofNat 64 (if high then 48 else 0) := by
  cases high <;> rfl

private theorem laneFits (high : Bool) (i : Fin 6) :
    (if high then 48 else 0) + i.val * 8 + 8 ≤ 96 := by
  have bound := i.isLt
  cases high <;> simp <;> omega

private theorem limbs_injective (left right : List Word) (h : left.length = right.length)
    (value : Crypto.Kzg.FrMul.pack left = Crypto.Kzg.FrMul.pack right) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons a as ih =>
    cases right with
    | nil => simp at h
    | cons b bs =>
      change a.toNat + Crypto.Kzg.FrMul.wordRadix * Crypto.Kzg.FrMul.pack as =
        b.toNat + Crypto.Kzg.FrMul.wordRadix * Crypto.Kzg.FrMul.pack bs at value
      have lo := congrArg (fun n : Nat => n % Crypto.Kzg.FrMul.wordRadix) value
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt
        (show a.toNat < Crypto.Kzg.FrMul.wordRadix from a.isLt), Nat.mod_eq_of_lt
        (show b.toNat < Crypto.Kzg.FrMul.wordRadix from b.isLt)] at lo
      have eq := BitVec.eq_of_toNat_eq lo
      subst b
      have tail : Crypto.Kzg.FrMul.pack as = Crypto.Kzg.FrMul.pack bs := by
        have canceled := Nat.add_left_cancel value
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < Crypto.Kzg.FrMul.wordRadix) canceled
      rw [ih bs (by simpa only [List.length_cons, Nat.succ.injEq] using h) tail]

theorem words_injective (a b : Words) (h : a.value = b.value) : a = b := by
  have packed := limbs_injective (Crypto.BlsFpMul.limbs a) (Crypto.BlsFpMul.limbs b) rfl
    (by simpa only [Crypto.BlsFpMul.limbs_value] using h)
  cases a
  cases b
  simp only [Crypto.BlsFpMul.limbs, List.cons.injEq] at packed
  rcases packed with ⟨rfl, rfl, rfl, rfl, rfl, rfl, _⟩
  rfl

theorem binary_access {base : Word} (c : Invocation base) {s : Arm64.State}
    (i : Fin 8) (a b : Operand) (ctx : Context base c.cpu s)
    (x : s.readReg64 .x1 = a.resolve (layout c.cpu)) (y : s.readReg64 .x2 = b.resolve (layout c.cpu))
    (z : s.readReg64 .x0 = workAddress (layout c.cpu) i)
    (canA : reduced (read (layout c.cpu) s.mem a)) (canB : reduced (read (layout c.cpu) s.mem b)) :
    BinaryAccess s (constants base).base := by
  have valid := layout_valid c
  let out := workAddress (layout c.cpu) i
  have d := operand_valid valid (.scratch i)
  have short : (Region.mk out 48).Valid := by
    change out.toNat + 96 ≤ 2^64 at d
    change out.toNat + 48 ≤ 2^64
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro high lane
    rw [x, lane_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read _ _ (operand_valid valid a) (area_read c ctx a) _ _ (laneFits high lane)
  · intro high lane
    rw [y, lane_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read _ _ (operand_valid valid b) (area_read c ctx b) _ _ (laneFits high lane)
  · intro high lane
    rw [z, lane_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write _ _ (operand_valid valid (.scratch i)) (area_write c ctx i) _ _ (laneFits high lane)
  · intro lane
    exact caller_region_read _ _ c.constantsValid (fun p h => ctx.readable p 1 (c.readConstants p h)) _ _
      (by change _ ≤ 56; have := lane.isLt; omega)
  · apply words_injective
    rw [← packed_words, ctx.modulus, Crypto.BlsFpNeg.modulusWords_value]
  · rw [x]; exact canA
  · rw [y]; exact canB
  · rw [x,z]; exact high_outside _ _ d (operand_valid valid a) (area_alias c i a)
  · rw [y,z]; exact high_outside _ _ d (operand_valid valid b) (area_alias c i b)
  · intro lane
    rw [z]
    apply caller_outside_delta _ short
    intro collision
    have inc := caller_region_contains_offset _ c.constantsValid lane.val (by change _ < 56; have := lane.isLt; omega)
    apply result_constants c i _ ⟨?_, inc⟩
    change _ ∧ _ < out.toNat + 48 at collision
    change _ ∧ _ < out.toNat + 96
    exact ⟨collision.1, by have := collision.2; omega⟩

theorem add_pool {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofInt 64 arm64AddDelta) (high : Bool) :
    BlsFp2Add.ARM64.constantAddr high {s with pc := s.pc + BitVec.ofNat 64 (BlsFp2Add.ARM64.phaseStart high)} =
      (constants base).base := by
  cases high <;> simp only [BlsFp2Add.ARM64.constantAddr, pc, constants, BlsFp2Mul.ARM64.constants,
    BlsFp2Mul.ARM64.wordRegion, BitVec.add_assoc] <;> rfl

theorem subtract_pool {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofInt 64 arm64SubDelta) (high : Bool) :
    BlsFp2Sub.ARM64.constantAddr high {s with pc := s.pc + BitVec.ofNat 64 (BlsFp2Sub.ARM64.phaseStart high)} =
      (constants base).base := by
  cases high <;> simp only [BlsFp2Sub.ARM64.constantAddr, pc, constants, BlsFp2Mul.ARM64.constants,
    BlsFp2Mul.ARM64.wordRegion, BitVec.add_assoc] <;> rfl

private theorem binary_left {s : Arm64.State} {p : Word} (b : BinaryAccess s p) (high : Bool) :
    (readWords s.mem (s.readReg64 .x1 + offset high)).value < BlsFpNeg.modulus := by
  cases high
  · simpa only [show offset false = 0#64 from rfl, BitVec.add_zero] using b.leftCanonical.1
  · exact b.leftCanonical.2

private theorem binary_right {s : Arm64.State} {p : Word} (b : BinaryAccess s p) (high : Bool) :
    (readWords s.mem (s.readReg64 .x2 + offset high)).value < BlsFpNeg.modulus := by
  cases high
  · simpa only [show offset false = 0#64 from rfl, BitVec.add_zero] using b.rightCanonical.1
  · exact b.rightCanonical.2

theorem addition_operands {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofInt 64 arm64AddDelta) (b : BinaryAccess s (constants base).base)
    (high : Bool) :
    BlsFp2Add.ARM64.Operands high {s with pc := s.pc + BitVec.ofNat 64 (BlsFp2Add.ARM64.phaseStart high)} :=
  ⟨b.readLeft high, b.readRight high, (add_pool pc high).symm ▸ b.readPool, (add_pool pc high).symm ▸ b.poolValue,
    b.writeDst high, binary_left b high, binary_right b high⟩

theorem subtraction_operands {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofInt 64 arm64SubDelta) (b : BinaryAccess s (constants base).base)
    (high : Bool) :
    BlsFp2Sub.ARM64.Operands high {s with pc := s.pc + BitVec.ofNat 64 (BlsFp2Sub.ARM64.phaseStart high)} :=
  ⟨b.readLeft high, b.readRight high, (subtract_pool pc high).symm ▸ b.readPool,
    (subtract_pool pc high).symm ▸ b.poolValue, b.writeDst high, binary_left b high, binary_right b high⟩

end Crypto.BlsFp6Mul.ARM64
