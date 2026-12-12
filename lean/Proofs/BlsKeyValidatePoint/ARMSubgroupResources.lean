import Proofs.BlsKeyValidatePoint.ARMEnterSubgroup
import Proofs.ARM64.ImportedWholeCall

set_option maxRecDepth 17000
set_option maxHeartbeats 6750000

namespace Crypto.BlsKeyValidatePoint.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.BlsG1Uncompress.ARM64 (word_of_same_cells words_of_same_cells)
open Crypto.BlsG1InSubgroup.ARM64 (codeRegion fullStack scalarLiteral betaLiteral scalarBase
  sumBase productBase savedStack wrapperCaptured wrapper_capture_effect saved_slice)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_outside)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open EthLib.Cryptography.Bls (G1 blsX)

abbrev scaffold (base : Address) := scalarBase (subgroupBase base)

abbrev DoublePool (base : Address) :=
  BlsG1Double.Standard.ARM64.constantPool (BlsG1Mul.ARM64.Standard.doubleBase (scaffold base))

abbrev AddPool (base : Address) :=
  BlsG1Add.Standard.ARM64.constantPool (BlsG1Mul.ARM64.Standard.addBase (scaffold base))

abbrev OnePool (base : Address) :=
  BlsG1Add.Standard.ARM64.onePool (BlsG1Mul.ARM64.Standard.addBase (scaffold base))

abbrev ProductPool (base : Address) :=
  BlsFpMul.ARM64.StandardCall.modulusRegion (productBase (subgroupBase base))

abbrev SumPool (base : Address) :=
  BlsFpAdd.ARM64.Standard.modulusRegion (sumBase (subgroupBase base))

structure ImmutablePool (s : State) (pool : Region) : Prop where
  valid : pool.Valid
  outside : (stack s).Disjoint pool
  read : ∀ p, pool.Contains p → s.mem.canRead p 1 = true

abbrev SubgroupImage := BlsG1InSubgroup.ARM64.ImageKind

def codeFootprint (base : Address) : SubgroupImage → Region
  | .scalar (.add i) => BlsG1Add.Standard.ARM64.imageRegion (BlsG1Mul.ARM64.Standard.addBase (scaffold base)) i
  | .scalar (.double i) => BlsG1Double.Standard.ARM64.imageRegion (BlsG1Mul.ARM64.Standard.doubleBase (scaffold base)) i
  | .product => BlsFpMul.ARM64.StandardCall.imageRegion (productBase (subgroupBase base))
  | .sum => BlsFpAdd.ARM64.Standard.imageRegion (sumBase (subgroupBase base))
  | i => codeRegion (subgroupBase base) i

structure SubgroupStatic (base : Address) (s : State) : Prop where
  aligned : (subgroupBase base).toNat % 4 = 0
  code : ∀ i, (imageAt base (.subgroup i)).CodeLoaded s.mem
  codeValid : ∀ i, (codeRegion (subgroupBase base) i).Valid
  codeAway : ∀ i, (stack s).Disjoint (codeRegion (subgroupBase base) i)
  footprintValid : ∀ i, (codeFootprint base i).Valid
  footprintAway : ∀ i, (stack s).Disjoint (codeFootprint base i)
  doubles : ∀ op, ImmutablePool s (DoublePool base op)
  adds : ∀ op, ImmutablePool s (AddPool base op)
  one : ImmutablePool s (OnePool base)
  product : ImmutablePool s (ProductPool base)
  sum : ImmutablePool s (SumPool base)
  beta : ImmutablePool s (betaLiteral (subgroupBase base))
  scalar : ImmutablePool s (scalarLiteral (subgroupBase base))
  doublesValue : ∀ op, BlsFpNeg.ARM64.readWords s.mem (DoublePool base op).base = BlsFpNeg.modulusWords
  addsValue : ∀ op, BlsFpNeg.ARM64.readWords s.mem (AddPool base op).base = BlsFpNeg.modulusWords
  doubleInverse : s.mem.read64 ((DoublePool base .mul).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  addInverse : s.mem.read64 ((AddPool base .mul).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  oneValue : (BlsFpNeg.ARM64.readWords s.mem (OnePool base).base).value = 2^384 % BlsFpNeg.modulus
  productValue : BlsFpNeg.ARM64.readWords s.mem (ProductPool base).base = BlsFpNeg.modulusWords
  productInverse : s.mem.read64 ((ProductPool base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  sumValue : BlsFpNeg.ARM64.readWords s.mem (SumPool base).base = BlsFpNeg.modulusWords
  sumAligned : (SumPool base).base.toNat % 8 = 0
  betaValue : BlsFp2Mul.fieldValue s.mem (betaLiteral (subgroupBase base)).base = BlsFp6Mul.fromFp G1.beta
  betaAligned : (betaLiteral (subgroupBase base)).base.toNat % 8 = 0
  scalarValue : (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (scalarLiteral (subgroupBase base)).base).value = blsX

structure SubgroupCapture {base : Address} (s u : State) : Prop where
  geometry : BlsG1InSubgroup.ARM64.Captured u (wrapperCaptured u)
  outer : BlsG1Mul.ARM64.Standard.outerStack (wrapperCaptured u) = slice (fullStack u) 0 1952
  aligned : u.spAligned = true
  capturedAligned : (wrapperCaptured u).spAligned = true
  pointAligned : ((wrapperCaptured u).readReg64 .x19).toNat % 8 = 0
  rights : SubgroupStack u
  inside : ∀ p, (fullStack u).Contains p → (stack s).Contains p
  frame : ∀ p, ¬ (stack s).Contains p → (wrapperCaptured u).mem.cells p = s.mem.cells p
  readable : ∀ p w, u.mem.canRead p w = true → (wrapperCaptured u).mem.canRead p w = true
  writable : ∀ p w, u.mem.canWrite p w = true → (wrapperCaptured u).mem.canWrite p w = true

theorem subgroup_capture {base : Address} {s u : State} {events} {p : BlsG1Neg.Point}
    (res : ParserResources base s) (entry : PhysicalSubgroupEntry base s u events p) :
    SubgroupCapture (base := base) s u := by
  have valid := stack_valid res.stackAvailable
  have rights := subgroup_stack_rights entry.path valid entry.position entry.argument entry.result res.stackRead res.stackWrite
  have aligned : u.spAligned = true := by
    change ((u.sp &&& 15#64) == 0#64) = true
    rw [entry.position, BlsG1Double.ARM64.aligned_sub _ _ (beq_iff_eq.mp res.alignedStack) (by decide)]
    rfl
  have frameAligned := BlsG1Double.ARM64.aligned_sub _ 96#64 (beq_iff_eq.mp aligned) (by decide)
  have saveValid : (savedStack u).Valid := by
    rw [saved_slice]
    exact slice_valid _ _ _ rights.valid (by change 2288 + 96 ≤ 2384; decide) (by decide)
  have inChild (a) (held : (savedStack u).Contains a) : (fullStack u).Contains a := by
    rw [saved_slice] at held
    exact slice_inside _ _ _ rights.valid (by change 2288 + 96 ≤ 2384; decide) (by decide) a held
  have savedAddr : (savedStack u).base = u.sp - 96#64 := rfl
  have writable (i : Fin 12) :
      u.mem.canWrite (u.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← savedAddr]
    apply caller_region_write _ _ saveValid (fun a held => rights.write a (inChild a held))
    have limit := i.isLt
    change 8 * i.val + 8 ≤ 96
    omega
  have cap := wrapper_capture_effect u aligned frameAligned writable
  have outer : BlsG1Mul.ARM64.Standard.outerStack (wrapperCaptured u) = slice (fullStack u) 0 1952 := by
    unfold BlsG1Mul.ARM64.Standard.outerStack fullStack slice
    rw [cap.stack]
    congr 1
    bv_omega
  have capturedAligned : (wrapperCaptured u).spAligned = true := by
    change (((wrapperCaptured u).sp &&& 15#64) == 0#64) = true
    rw [cap.stack, BlsG1Double.ARM64.aligned_sub _ _ (beq_iff_eq.mp aligned) (by decide)]
    rfl
  have pointAligned : ((wrapperCaptured u).readReg64 .x19).toNat % 8 = 0 := by
    have alignment := congrArg BitVec.toNat (beq_iff_eq.mp aligned)
    change (u.sp.toNat &&& (2^4 - 1)) = 0 at alignment
    rw [Nat.and_two_pow_sub_one_eq_mod] at alignment
    rw [cap.input, entry.argument]
    omega
  have inside (a : Address) (held : (fullStack u).Contains a) : (stack s).Contains a := by
    rw [subgroup_stack entry.position] at held
    exact regionSlice_inside _ _ _ valid (by change 2384 ≤ 2640; decide) a held
  refine ⟨cap, outer, aligned, capturedAligned, pointAligned, rights, inside, ?_, ?_, ?_⟩
  · intro a away
    have outside : ¬ (savedStack u).Contains a := fun held => away (inside a (inChild a held))
    have delta := caller_outside_delta _ saveValid a outside
    rw [savedAddr] at delta
    rw [cap.memory, frameMem, writeWords_outside _ _ _ _ _ delta]
    exact entry.frame a away
  · intro a width read
    rw [cap.memory, frameMem]
    exact writeWords_canRead _ _ _ _ _ _ read
  · intro a width write
    rw [cap.memory, frameMem, Crypto.HMACSHA256.ARM64.writeWords_canWrite]
    exact write

theorem subgroup_admission {base : Address} {s u : State} {events} {p : BlsG1Neg.Point}
    (res : ParserResources base s) (sealed : SubgroupStatic base s)
    (entry : PhysicalSubgroupEntry base s u events p)
    (accepted : BlsG1Uncompress.reference (BlsG1Uncompress.ARM64.inputBytes s) = some p) :
    BlsG1InSubgroup.ARM64.InitialResources (subgroupBase base) u := by
  let address := subgroupBase base
  let captured := wrapperCaptured u
  have cap := subgroup_capture res entry
  have loaded (i : SubgroupImage) :
      (BlsG1InSubgroup.ARM64.wrapperImageAt address i).CodeLoaded captured.mem := by
    apply codeLoaded_of_cells (sealed.code i)
    intro off inside
    apply cap.frame
    intro overlaps
    exact sealed.codeAway i _ ⟨overlaps, caller_region_contains_offset _ (sealed.codeValid i) off inside⟩
  have away {area : Region} (outside : (stack s).Disjoint area) :
      (fullStack u).Disjoint area := fun a both => outside a ⟨cap.inside a both.1, both.2⟩
  have outsideOuter {area : Region} (outside : (stack s).Disjoint area) :
      (BlsG1Mul.ARM64.Standard.outerStack captured).Disjoint area := by
    intro a both
    apply away outside a
    exact ⟨slice_inside _ _ _ cap.rights.valid (by change 1952 ≤ 2384; decide) (by decide)
      a (cap.outer ▸ both.1), both.2⟩
  have read {area : Region} (pool : ImmutablePool s area) (a : Address) (held : area.Contains a) :
      captured.mem.canRead a 1 = true :=
    cap.readable a 1 (Crypto.BlsFp2Inverse.ARM64.keeps_read entry.path _ _ (pool.read a held))
  have same {area : Region} (pool : ImmutablePool s area) (a : Address) (held : area.Contains a) :
      captured.mem.cells a = s.mem.cells a :=
    cap.frame a (fun h => pool.outside a ⟨h, held⟩)
  have word {area : Region} (pool : ImmutablePool s area) (off : Nat) (fits : off + 8 ≤ area.bytes) :
      captured.mem.read64 (area.base + BitVec.ofNat 64 off) = s.mem.read64 (area.base + BitVec.ofNat 64 off) :=
    word_of_same_cells _ pool.valid off fits (same pool)
  have words {area : Region} (pool : ImmutablePool s area) (fits : 48 ≤ area.bytes) :
      BlsFpNeg.ARM64.readWords captured.mem area.base = BlsFpNeg.ARM64.readWords s.mem area.base :=
    words_of_same_cells _ pool.valid fits (same pool)
  have readStack (a : Address) (held : (fullStack u).Contains a) : captured.mem.canRead a 1 = true :=
    cap.readable a 1 (cap.rights.read a held)
  have writeStack (a : Address) (held : (fullStack u).Contains a) : captured.mem.canWrite a 1 = true :=
    cap.writable a 1 (cap.rights.write a held)
  have readPoint (a : Address) (held : (BlsG1InSubgroup.ARM64.originalPoint u).Contains a) :
      captured.mem.canRead a 1 = true := cap.readable a 1 (cap.rights.pointRead a held)
  have scalarMem : BlsG1InSubgroup.ARM64.ScalarMemory address u captured := by
    refine ⟨cap.rights.valid, readStack, writeStack, cap.rights.pointValid, cap.rights.pointApart,
      readPoint, sealed.scalar.valid, away sealed.scalar.outside, read sealed.scalar,
      fun op => away (sealed.adds op).outside, away sealed.one.outside, ?_⟩
    intro i
    exact away (sealed.footprintAway (.scalar (.add i)))
  have addCode : BlsG1Mul.ARM64.Standard.EntryCode (scalarBase address) captured := by
    refine ⟨fun i => loaded (.scalar (.double i)), fun i => sealed.footprintValid (.scalar (.double i)),
      fun i => outsideOuter (sealed.footprintAway (.scalar (.double i))),
      fun op => (sealed.doubles op).valid, fun op => outsideOuter (sealed.doubles op).outside,
      fun op => read (sealed.doubles op), ?_, ?_,
      fun i => loaded (.scalar (.add i)), fun i => sealed.footprintValid (.scalar (.add i)),
      fun i => outsideOuter (sealed.footprintAway (.scalar (.add i))),
      fun op => (sealed.adds op).valid, fun op => outsideOuter (sealed.adds op).outside,
      fun op => read (sealed.adds op), ?_, ?_,
      sealed.one.valid, outsideOuter sealed.one.outside, read sealed.one, ?_⟩
    · intro op
      exact (words (sealed.doubles op) (by cases op <;> exact of_decide_eq_true rfl)).trans
        (sealed.doublesValue op)
    · exact (word (sealed.doubles .mul) 48 (by exact of_decide_eq_true rfl)).trans sealed.doubleInverse
    · intro op
      exact (words (sealed.adds op) (by cases op <;> exact of_decide_eq_true rfl)).trans (sealed.addsValue op)
    · exact (word (sealed.adds .mul) 48 (by exact of_decide_eq_true rfl)).trans sealed.addInverse
    · rw [words sealed.one (by exact of_decide_eq_true rfl)]
      exact sealed.oneValue
  have scalarCorrect : (Crypto.P256.ModAdd.ARM64.readLimbs captured.mem (scalarLiteral address).base).value = blsX := by
    have w0 := word sealed.scalar 0 (by change 0 + 8 ≤ 32; decide)
    simp only [BitVec.add_zero] at w0
    have sameScalar :
        Crypto.P256.ModAdd.ARM64.readLimbs captured.mem (scalarLiteral address).base =
          Crypto.P256.ModAdd.ARM64.readLimbs s.mem (scalarLiteral address).base := by
      dsimp only [address]
      simp only [Crypto.P256.ModAdd.ARM64.readLimbs, w0, word sealed.scalar 8 (by change 8 + 8 ≤ 32; decide),
        word sealed.scalar 16 (by change 16 + 8 ≤ 32; decide), word sealed.scalar 24 (by change 24 + 8 ≤ 32; decide)]
    rw [sameScalar]
    exact sealed.scalarValue
  have scalar : BlsG1InSubgroup.ARM64.ScalarAuthority address u captured :=
    ⟨scalarMem, loaded (.scalar .wrapper), addCode, cap.capturedAligned, scalarCorrect⟩
  have mem : BlsG1InSubgroup.ARM64.FieldMemory address u captured :=
    ⟨cap.rights.valid, readStack, writeStack, cap.rights.pointValid, cap.rights.pointApart,
      readPoint, sealed.beta.valid, away sealed.beta.outside, read sealed.beta⟩
  have mul : BlsG1InSubgroup.ARM64.FieldMul.Resources address u captured :=
    ⟨loaded .product, sealed.footprintValid .product, away (sealed.footprintAway .product),
      sealed.product.valid, away sealed.product.outside, read sealed.product,
      (words sealed.product (by exact of_decide_eq_true rfl)).trans sealed.productValue,
      (word sealed.product 48 (by exact of_decide_eq_true rfl)).trans sealed.productInverse⟩
  have add : BlsG1InSubgroup.ARM64.FieldAdd.Resources address u captured :=
    ⟨loaded .sum, sealed.footprintValid .sum, away (sealed.footprintAway .sum),
      sealed.sum.valid, away sealed.sum.outside, read sealed.sum, sealed.sumAligned,
      (words sealed.sum (by exact of_decide_eq_true rfl)).trans sealed.sumValue⟩
  have plan : BlsG1InSubgroup.ARM64.FieldPlanContext address u captured :=
    ⟨cap.geometry.stack, cap.geometry.input, loaded .wrapper, mem, mul, add, cap.capturedAligned,
      cap.pointAligned, sealed.betaAligned, sealed.aligned⟩
  have valid := BlsG1Decode.uncompress_point_valid accepted
  refine ⟨entry.entry, entry.path.keeps_code (sealed.code .wrapper), entry.live, cap.aligned,
    cap.rights.valid, cap.rights.read, cap.rights.write, cap.rights.flagValid, cap.rights.flagApart,
    cap.rights.flagWrite, entry.point.symm ▸ valid.1, ?_, scalar, plan,
    (fun op => away (sealed.doubles op).outside), ?_⟩
  · rw [BlsG1InSubgroup.ARM64.inputPoint, entry.point]
    exact valid.2
  · rw [BlsFp2Mul.fieldValue, words sealed.beta (by exact of_decide_eq_true rfl)]
    exact sealed.betaValue

end Crypto.BlsKeyValidatePoint.ARM64
