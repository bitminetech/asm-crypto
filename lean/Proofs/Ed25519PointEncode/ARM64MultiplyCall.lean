import Proofs.Ed25519PointEncode.ARM64FreezeCall

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.FeMul.ARM64 (leftAddr rightAddr resultAddr scratchRegion)

def multiplyStage (x : Bool) : FieldStage := if x then .multiplyX else .multiplyY
def coordinateOffset (x : Bool) : Nat := if x then 0 else 32

theorem disjointSlices {r : Region} (rValid : r.Valid) {lo lowCount hi highCount : Nat}
    (firstFits : lo + lowCount ≤ r.bytes) (secondFits : hi + highCount ≤ r.bytes)
    (lowPositive : 0 < lowCount) (highPositive : 0 < highCount) (apart : lo + lowCount ≤ hi) :
    (slice r lo lowCount).Disjoint (slice r hi highCount) := by
  intro p h
  obtain ⟨lower, upper⟩ := h
  unfold Region.Contains at lower upper
  rw [slice_base rValid firstFits lowPositive] at lower
  rw [slice_base rValid secondFits highPositive] at upper
  change _ ∧ p.toNat < r.base.toNat + lo + lowCount at lower
  change r.base.toNat + hi ≤ p.toNat ∧ _ at upper
  omega

theorem mulResult {base : Word} {c : Invocation base} {s : State}
    (x : Bool) (tail : FieldTail c s (multiplyStage x)) :
    fieldRegion (resultAddr ((multiplyStage x).enter s)) = slice (stackRegion c.cpu) (freezeSourceOffset x) 32 := by
  cases x
  · simp only [multiplyStage, Bool.false_eq_true, if_false, if_true]
    rw [show resultAddr _ = _ from multiplyY_destination s, tail.stack]
    change (⟨c.cpu.sp - 192#64 + 64#64, 32⟩ : Region) = ⟨c.cpu.sp - 448#64 + 320#64, 32⟩
    congr 1
    bv_omega
  · simp only [multiplyStage, Bool.false_eq_true, if_false, if_true]
    rw [show resultAddr _ = _ from multiplyX_destination s, tail.stack]
    change (⟨c.cpu.sp - 192#64 + 32#64, 32⟩ : Region) = ⟨c.cpu.sp - 448#64 + 288#64, 32⟩
    congr 1
    bv_omega

theorem mulLeft {base : Word} {c : Invocation base} {s : State}
    (x : Bool) (tail : FieldTail c s (multiplyStage x)) :
    fieldRegion (leftAddr ((multiplyStage x).enter s)) = slice (inputRegion c.cpu) (coordinateOffset x) 32 := by
  rw [show leftAddr _ = _ from ((multiplyStage x).arguments s).1]
  cases x
  · rw [show (multiplyStage false).operand1 s = s.readReg64 .x20 + 32#64 from rfl, tail.point]
    rfl
  · rw [show (multiplyStage true).operand1 s = s.readReg64 .x20 from rfl, tail.point]
    simp [fieldRegion, slice, coordinateOffset]

theorem mulRight {base : Word} {c : Invocation base} {s : State}
    (x : Bool) (tail : FieldTail c s (multiplyStage x)) :
    fieldRegion (rightAddr ((multiplyStage x).enter s)) = slice (stackRegion c.cpu) 256 32 := by
  rw [show rightAddr _ = _ from ((multiplyStage x).arguments s).2.1]
  have right : (multiplyStage x).operand2 s = s.sp := by cases x <;> rfl
  rw [right, tail.stack]
  change (⟨c.cpu.sp - 192#64, 32⟩ : Region) = ⟨c.cpu.sp - 448#64 + 256#64, 32⟩
  congr 1
  bv_omega

theorem mulScratch {base : Word} {c : Invocation base} {s : State}
    (x : Bool) (tail : FieldTail c s (multiplyStage x)) :
    scratchRegion ((multiplyStage x).enter s) = slice (stackRegion c.cpu) 192 64 := by
  unfold scratchRegion Crypto.X25519.Mul.ARM64.scratch
  rw [((multiplyStage x).arguments s).2.2.2.2.1, tail.stack]
  change (⟨c.cpu.sp - 192#64 - 64#64, 64⟩ : Region) = ⟨c.cpu.sp - 448#64 + 192#64, 64⟩
  congr 1
  bv_omega

set_option maxHeartbeats 3000000 in
def childMultiply {base : Word} {c : Invocation base} {s : State}
    (x : Bool) (tail : FieldTail c s (multiplyStage x)) :
    Crypto.Ed25519.FeMul.ARM64.Standard.Invocation (multiplyRegion base).base := by
  let child := (multiplyStage x).enter s
  have args := (multiplyStage x).arguments s
  have lhs := args.1
  have rhs := args.2.1
  have sp := args.2.2.2.2.1
  have live := args.2.2.2.2.2.1
  have mem := args.2.2.2.2.2.2.1
  have pc := args.2.2.2.2.2.2.2.1
  have lr := args.2.2.2.2.2.2.2.2
  have resultRegion := mulResult x tail
  have leftRegion := mulLeft x tail
  have rightRegion := mulRight x tail
  have scratch := mulScratch x tail
  have leftFits : coordinateOffset x + 32 ≤ 128 := by cases x <;> decide
  have rightFits : 256 + 32 ≤ 448 := by decide
  have resultFits : freezeSourceOffset x + 32 ≤ 448 := by cases x <;> decide
  have scratchFits : 192 + 64 ≤ 448 := by decide
  have lowerResult : 256 + 32 ≤ freezeSourceOffset x := by cases x <;> decide
  have earlierScratch : 192 + 64 ≤ freezeSourceOffset x := by cases x <;> decide
  have leftInside : ∀ p, (fieldRegion (leftAddr child)).Contains p → (inputRegion c.cpu).Contains p := by
    rw [leftRegion]
    exact slice_inside c.inputFits leftFits (by decide)
  have rightInside : ∀ p, (fieldRegion (rightAddr child)).Contains p → (stackRegion c.cpu).Contains p := by
    rw [rightRegion]
    exact slice_inside c.stackValid rightFits (by decide)
  have resultInside : ∀ p, (fieldRegion (resultAddr child)).Contains p → (stackRegion c.cpu).Contains p := by
    rw [resultRegion]
    exact slice_inside c.stackValid resultFits (by decide)
  have scratchInside : ∀ p, (scratchRegion child).Contains p → (stackRegion c.cpu).Contains p := by
    rw [scratch]
    exact slice_inside c.stackValid scratchFits (by decide)
  have rightAligned : (rightAddr child).toNat % 8 = 0 := by
    change (child.readReg64 .x1).toNat % 8 = 0
    rw [rhs]
    cases x <;> exact tail.localsAligned
  refine {
    cpu := child
    pc := ?_
    live := live.trans tail.live
    code := by rw [show child.mem = s.mem from mem]; exact tail.multiplier
    codeExtent := c.multiplierFits
    resultExtent := by rw [resultRegion]; exact slice_valid c.stackValid resultFits (by decide)
    leftExtent := by rw [leftRegion]; exact slice_valid c.inputFits leftFits (by decide)
    rightExtent := by rw [rightRegion]; exact slice_valid c.stackValid rightFits (by decide)
    stackExtent := by rw [scratch]; exact slice_valid c.stackValid scratchFits (by decide)
    stackLeftDisjoint := fun p h => c.stackShared p (scratchInside p h.1)
      (.inr (.inr (.inr (.inr (.inr (leftInside p h.2))))))
    stackRightDisjoint := by
      rw [scratch, rightRegion]
      exact disjointSlices c.stackValid scratchFits rightFits (by decide) (by decide) (by decide)
    stackResultDisjoint := by
      rw [scratch, resultRegion]
      exact disjointSlices c.stackValid scratchFits resultFits (by decide) (by decide) earlierScratch
    stackCodeDisjoint := fun p h => c.stackShared p (scratchInside p h.1) (.inr (.inr (.inl h.2)))
    codeDisjoint := fun p h => c.stackShared p (resultInside p h.1) (.inr (.inr (.inl h.2)))
    alignedResult := ?_
    alignedLeft := ?_
    alignedRight := rightAligned
    alignedStack := by change (child.sp &&& 15 == 0) = true; rw [sp]; exact tail.stackAligned
    alignedReturn := ?_
    readLeft := fun p h => mem ▸ tail.pointRead p (leftInside p h)
    readRight := fun p h => mem ▸ tail.stackRead p (rightInside p h)
    readStack := fun p h => mem ▸ tail.stackRead p (scratchInside p h)
    writeStack := fun p h => mem ▸ tail.stackWrite p (scratchInside p h)
    writeResult := fun p h => mem ▸ tail.stackWrite p (resultInside p h)
    separateLeft := fun p h => c.stackShared p (resultInside p h.1)
      (.inr (.inr (.inr (.inr (.inr (leftInside p h.2))))))
    separateRight := by
      rw [resultRegion, rightRegion]
      exact fun p h => disjointSlices c.stackValid rightFits resultFits (by decide) (by decide) lowerResult p h.symm
  }
  · rw [show child.pc = _ from pc, tail.pc]
    cases x
    · change base + 72#64 + 1208#64 = base + 1280#64
      rw [BitVec.add_assoc]
      rfl
    · change base + 56#64 + 1224#64 = base + 1280#64
      rw [BitVec.add_assoc]
      rfl
  · change (child.readReg64 .x2).toNat % 8 = 0
    cases x
    · change ((FieldStage.multiplyY.enter s).readReg64 .x2).toNat % 8 = 0
      rw [multiplyY_destination s]
      exact alignedOffset s.sp 64 tail.localsAligned (by decide)
    · change ((FieldStage.multiplyX.enter s).readReg64 .x2).toNat % 8 = 0
      rw [multiplyX_destination s]
      exact alignedOffset s.sp 32 tail.localsAligned (by decide)
  · change (child.readReg64 .x0).toNat % 8 = 0
    rw [lhs]
    cases x
    · rw [show (multiplyStage false).operand1 s = s.readReg64 .x20 + 32#64 from rfl, tail.point]
      exact alignedOffset _ _ c.inputAligned (by decide)
    · rw [show (multiplyStage true).operand1 s = s.readReg64 .x20 from rfl, tail.point]
      exact c.inputAligned
  · rw [show child.readReg64 .lr = _ from lr, tail.pc, BitVec.add_assoc]
    have align (off : Word) (h : off.toNat % 4 = 0) : (base + off).toNat % 4 = 0 := by
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64)]
      have := c.codeAligned
      omega
    cases x
    · exact align 88#64 (by decide)
    · exact align 72#64 (by decide)

end Crypto.Ed25519.PointEncode.ARM64
