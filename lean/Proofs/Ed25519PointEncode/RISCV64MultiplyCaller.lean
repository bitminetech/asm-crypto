import Proofs.Ed25519PointEncode.RISCV64FieldAreas

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices alignedOffset)

local notation "mulCode" => Crypto.Ed25519.FeMul.RISCV64.codeRegion
local notation "mulScratch" => Crypto.Ed25519.FeMul.RISCV64.scratchRegion
local notation "mulLeft" => Crypto.Ed25519.FeMul.RISCV64.leftAddr
local notation "mulRight" => Crypto.Ed25519.FeMul.RISCV64.rightAddr
local notation "mulOutput" => Crypto.Ed25519.FeMul.RISCV64.resultAddr

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
def multiplyCaller {base : Addr} {c : Invocation base} {s : CPU}
    (aligned : base.toNat % 8 = 0) (x : Bool) (tail : FieldTail c (multiplyStage x) s) :
    Crypto.Ed25519.FeMul.RISCV64.Standard.Invocation (multiplyBase base) := by
  let u := execute (multiplyStage x).code s
  have left := multiplyLeft x tail
  have right := multiplyRight x tail
  have output := multiplyOutput x tail
  have scratch := multiplyScratch x tail
  have inSpan : pointOffset x + 32 ≤ (inputRegion c.cpu).bytes := by
    change pointOffset x + 32 ≤ 128
    cases x <;> decide
  have outSpan : looseOffset x + 32 ≤ 480 := by cases x <;> decide
  have rightArea := tail.stackSlice (by decide : 272 + 32 ≤ 480) (by decide) (by decide)
  have outArea := tail.stackSlice outSpan (by cases x <;> decide) (by decide : 0 < 32)
  have scratchArea := tail.stackSlice (by decide : 208 + 64 ≤ 480) (by decide) (by decide)
  have landing : u.pc = multiplyBase base := by
    have effect := tail.enterPC
    cases x <;> exact effect
  have text := tail.codeSurvives tail.multiply
  have childMul : mulCode (multiplyBase base) = Crypto.Ed25519.FePow.RISCV64.multiplierRegion (powerBase base) := by
    unfold Crypto.Ed25519.FeMul.RISCV64.codeRegion Crypto.Ed25519.FePow.RISCV64.multiplierRegion
    congr 1
    simp only [multiplyBase, powerBase, BitVec.add_assoc]
    rfl
  have inputInside p (h : (fieldRegion (mulLeft u)).Contains p) : (inputRegion c.cpu).Contains p :=
    slice_inside c.inputRAM.noWrap inSpan (by decide) p (left ▸ h)
  have outputInside p (h : (fieldRegion (mulOutput u)).Contains p) : (stackRegion c.cpu).Contains p :=
    slice_inside c.stack.ram.noWrap outSpan (by decide) p (output ▸ h)
  have scratchInside p (h : (mulScratch u).Contains p) : (stackRegion c.cpu).Contains p :=
    slice_inside c.stack.ram.noWrap (by simp [stackRegion]) (by decide) p (scratch ▸ h)
  have sharedInput p (h : (inputRegion c.cpu).Contains p) : readFootprint base c.cpu p :=
    .inr (.inr (.inr (.inr (.inr h))))
  have sharedCode p (h : (mulCode (multiplyBase base)).Contains p) : readFootprint base c.cpu p :=
    .inr (.inr (.inl (childMul ▸ h)))
  have readable p (h : (fieldRegion (mulLeft u)).Contains p) : u.mem.canRead p 1 = true :=
    ((multiplyStage x).argumentEffect s).memory.symm ▸ tail.inputRead p (inputInside p h)
  refine {
    cpu := u
    pc := landing
    code := text.loaded
    baseAligned := alignedOffset _ _ aligned (by decide)
    stackAligned := tail.enterAligned
    resultAligned := ?_
    leftAligned := ?_
    rightAligned := ?_
    returnAligned := tail.linkEven
    codeExtent := text.ram.noWrap
    resultExtent := output.symm ▸ outArea.ram.noWrap
    leftExtent := left.symm ▸ slice_valid c.inputRAM.noWrap inSpan (by decide)
    rightExtent := right.symm ▸ rightArea.ram.noWrap
    scratchExtent := scratch.symm ▸ scratchArea.ram.noWrap
    scratchLeft := fun p h => c.stackShared p (scratchInside p h.1) (sharedInput _ (inputInside p h.2))
    scratchRight := ?_
    scratchOutput := ?_
    scratchCode := fun p h => c.stackShared p (scratchInside p h.1) (sharedCode _ h.2)
    separateLeft := fun p h => c.stackShared p (outputInside p h.1) (sharedInput _ (inputInside p h.2))
    separateRight := ?_
    separateCode := fun p h => c.stackShared p (outputInside p h.1) (sharedCode _ h.2)
    executable := text.exec
    writable := fun p h => (areaAccess outArea p (output ▸ h)).2
    leftReadable := readable
    rightReadable := fun p h => (areaAccess rightArea p (right ▸ h)).1
    scratchReadable := fun p h => (areaAccess scratchArea p (scratch ▸ h)).1
    scratchWritable := fun p h => (areaAccess scratchArea p (scratch ▸ h)).2 }
  · change (fieldRegion (mulOutput u)).base.toNat % 8 = 0
    rw [output]
    exact outArea.aligned
  · change (fieldRegion (mulLeft u)).base.toNat % 8 = 0
    rw [left]
    exact alignedOffset _ _ c.inputAligned (by cases x <;> decide)
  · change (fieldRegion (mulRight u)).base.toNat % 8 = 0
    rw [right]
    exact rightArea.aligned
  · rw [scratch, right]
    exact disjointSlices c.stack.ram.noWrap (by simp [stackRegion]) (by simp [stackRegion])
      (by decide) (by decide) (by decide)
  · rw [scratch, output]
    exact disjointSlices c.stack.ram.noWrap (by simp [stackRegion]) outSpan
      (by decide) (by decide) (by cases x <;> decide)
  · rw [output, right]
    intro p h
    exact disjointSlices (lo := 272) (lowCount := 32) (hi := looseOffset x) (highCount := 32)
      c.stack.ram.noWrap (by simp [stackRegion]) outSpan (by decide) (by decide) (by cases x <;> decide) p h.symm

end Crypto.Ed25519.PointEncode.RISCV64
