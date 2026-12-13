import Proofs.Ed25519Verify.ARM64RootDecode
import Proofs.Ed25519Sign.ARM64PointMulSchedule

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.PointMul.ARM64 (Invocation stackRegion inputPoint inputScalar outputPoint roundStack
  RoundWorkspace pointMulProgram doubleBase addBase doubleCode addCode borrow)
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.HMACSHA256 (regionSlice stackRegion_valid regionSlice_inside)
open Crypto.Ed25519.Sign.ARM64.Multiply (ChildImages LinkedFootprint)

def multiplyBase (base : BitVec 64) := base + 0x7b0#64

structure MultiplyOperands (s : State) (root : BitVec 64) : Prop where
  depth : s.sp = root - 704#64
  frame : Stack root s.mem
  scalar : (inputScalar s).Valid
  scalarRead : ∀ p, (inputScalar s).Contains p → s.mem.canRead p 1 = true
  scalarApart : (stackRegion s).Disjoint (inputScalar s)
  point : (inputPoint s).Valid
  pointRead : ∀ p, (inputPoint s).Contains p → s.mem.canRead p 1 = true
  pointApart : (stackRegion s).Disjoint (inputPoint s)
  formed : WellFormed (pointAt s (inputPoint s).base)
  destination : (outputPoint s).Valid
  destinationInside : ∀ p, (outputPoint s).Contains p → (localFrame root).Contains p
  destinationApart : (stackRegion s).Disjoint (outputPoint s)
  separateInput : (outputPoint s).Disjoint (inputPoint s)
  separateScalar : (outputPoint s).Disjoint (inputScalar s)

private theorem multiply_slices {root : BitVec 64} {s : State} (depth : s.sp = root - 704#64) :
    regionSlice (localFrame root) 0 1216 = stackRegion s ∧
      regionSlice (localFrame root) 0 1120 = roundStack { s with sp := s.sp - 480#64 } := by
  have area := childSlice depth (n := 1216) (by decide)
  refine ⟨area, ?_⟩
  unfold regionSlice roundStack
  change (⟨(localFrame root).base + 0#64, 1120⟩ : Region) = ⟨s.sp - 480#64 - 736#64, 1120⟩
  rw [BitVec.add_zero, BitVec.sub_sub]
  have p := congrArg Region.base area
  change (localFrame root).base + 0#64 = s.sp - 1216#64 at p
  rw [BitVec.add_zero] at p
  exact congrArg (fun x => (⟨x, 1120⟩ : Region)) p

set_option maxRecDepth 10000 in
def multiply_admit {child root : BitVec 64} {s : State}
    (entry : s.pc = child) (live : s.status = .Running)
    (linkAlign : (s.readReg64 .lr).toNat % 4 = 0)
    (args : MultiplyOperands s root)
    (images : ChildImages child (root - 128#64) s.mem) : Invocation child := by
  let round : State := {s with sp := s.sp - 480#64}
  have region := multiply_slices args.depth
  have spaces := args.frame.space
  have spNat : s.sp.toNat = root.toNat - 704 := by
    rw [args.depth, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 704 ≤ root.toNat; omega))]
    rfl
  have roundSP : round.sp = root - 1184#64 := by
    change s.sp - 480#64 = _
    rw [args.depth, BitVec.sub_sub]
    rfl
  have roundNat : round.sp.toNat = root.toNat - 1184 := by
    rw [roundSP, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1184 ≤ root.toNat; omega))]
    rfl
  have old : Crypto.Ed25519.Sign.ARM64.localFrame (root - 128#64) = regionSlice (localFrame root) 0 1792 := by
    change (⟨root - 128#64 - 1792#64, 1792⟩ : Region) = ⟨root - 1920#64 + 0#64, 1792⟩
    rw [BitVec.sub_sub, BitVec.add_zero]
    rfl
  have stackOld (p : BitVec 64) (hit : (stackRegion s).Contains p) :
      (Crypto.Ed25519.Sign.ARM64.localFrame (root - 128#64)).Contains p := by
    rw [← region.1] at hit
    rw [old]
    have valid := (args.frame.slice 0 1792 (by decide)).1
    have inside := regionSlice_inside _ 0 1216 valid (by decide : 0 + 1216 ≤ 1792) p
    exact inside (by simpa [regionSlice] using hit)
  have roundOld (p : BitVec 64) (hit : (roundStack round).Contains p) :
      (Crypto.Ed25519.Sign.ARM64.localFrame (root - 128#64)).Contains p := by
    change (roundStack {s with sp := s.sp - 480#64}).Contains p at hit
    rw [← region.2] at hit
    rw [old]
    have valid := (args.frame.slice 0 1792 (by decide)).1
    have inside := regionSlice_inside _ 0 1120 valid (by decide : 0 + 1120 ≤ 1792) p
    exact inside (by simpa [regionSlice] using hit)
  have inRoot (p : BitVec 64) (hit : (stackRegion s).Contains p) : (localFrame root).Contains p :=
    (args.frame.slice 0 1216 (by decide)).2.1 p (region.1 ▸ hit)
  have inRound (p : BitVec 64) (hit : (roundStack round).Contains p) : (localFrame root).Contains p :=
    (args.frame.slice 0 1120 (by decide)).2.1 p (region.2 ▸ hit)
  have workspace : RoundWorkspace child round := by
    refine ⟨?_, ?_, ?_, images.align, fun p hit => args.frame.readable p (inRound p hit),
      fun p hit => args.frame.writable p (inRound p hit), fun p hit => images.doubleSeparate p (roundOld p hit),
      fun p hit => images.addSeparate p (roundOld p hit), ?_, images.doubleText, images.doubleChild,
      images.doubleFits, images.doubleChildFits, images.addText, images.addChild, images.addFits,
      images.addChildFits, images.coefficientFits, images.coefficientLoaded, images.coefficientRead⟩
    · rw [roundNat]; omega
    · rw [roundNat]; have := root.isLt; omega
    · apply beq_iff_eq.mpr
      change round.sp &&& 15#64 = 0#64
      rw [roundSP]
      exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 1184 (by omega) (by decide) args.frame.aligned
    · exact fun p hit => images.coefficientSeparate p ⟨roundOld p hit.1, hit.2⟩
  refine {
    cpu := s
    entry := entry
    running := live
    wrapper := images.wrapper
    stackFits := by rw [spNat]; omega
    stackAligned := ?_
    stackRead := fun p h => args.frame.readable p (inRoot p h)
    stackWrite := fun p h => args.frame.writable p (inRoot p h)
    inputFits := args.point
    inputRead := args.pointRead
    inputSeparate := args.pointApart
    inputValid := args.formed
    scalarFits := args.scalar
    scalarRead := args.scalarRead
    scalarSeparate := args.scalarApart
    outputFits := args.destination
    outputWrite := fun p h => args.frame.writable p (args.destinationInside p h)
    outputSeparate := args.destinationApart
    outputInput := args.separateInput
    outputScalar := args.separateScalar
    link := linkAlign
    workspace := workspace
    coefficientStack := fun p hit => images.coefficientSeparate p ⟨stackOld p hit.1, hit.2⟩ }
  apply beq_iff_eq.mpr
  change s.sp &&& 15#64 = 0#64
  rw [args.depth]
  exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 704 (by omega) (by decide) args.frame.aligned

theorem multiply_ownership {child root : BitVec 64} {s : State} {scope : BorrowScope}
    (args : MultiplyOperands s root)
    (linked : LinkedFootprint scope child)
    (frame : ∀ p, (localFrame root).Contains p → scope.exclusive p)
    (scalar : ∀ p, (inputScalar s).Contains p → scope.protected p)
    (point : ∀ p, (inputPoint s).Contains p → scope.protected p) :
    Crypto.Ed25519.Sign.ARM64.Multiply.Ownership child s scope := by
  have stackKnown (p : BitVec 64) (hit : (stackRegion s).Contains p) : scope.exclusive p :=
    frame p ((args.frame.slice 0 1216 (by decide)).2.1 p ((multiply_slices args.depth).1 ▸ hit))
  have writes (p : BitVec 64) : (borrow child s).exclusive p → scope.exclusive p := by
    rintro (scratch | result)
    · exact stackKnown p scratch
    · exact frame p (args.destinationInside p result)
  refine ⟨?_, writes⟩
  rintro p (read | write)
  · rcases read with rootCode | dbl | add | coeff | input | sc
    · exact linked.root p rootCode
    · exact linked.double p dbl
    · exact linked.add p add
    · exact linked.coefficient p coeff
    · exact scalar p input
    · exact point p sc
  · exact .inr (writes p write)

end Crypto.Ed25519.Verify.ARM64
