import Proofs.BlsFp6Inverse.ARMAddSubAccess

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Crypto.BlsFp6Inverse.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (reduced)
namespace add

open Crypto.BlsFp2AddStandard.ARM64
  (Call Routes wrapper scalar frame left right dst lane wrapperRegion scalarRegion pool finish
    values memInput run output_word answer result_state preserved outside_result)

def addBase (base : Word) := childBase base arm64AddDelta

private theorem pool_link (base : Word) : pool (addBase base) = squarePool base .add := by
  unfold pool addBase squarePool squareBase childBase Crypto.BlsFp2AddStandard.ARM64.scalarBase
    Crypto.BlsFp2SquareStandard.ARM64.constants Crypto.BlsFpAdd.ARM64.Standard.modulusRegion
  simp only [BitVec.add_assoc]
  rfl

private theorem lanes (r : Region) :
    (lane r false).base = r.base ∧ (lane r true).base = r.base + 48#64 := by
  simp [lane, Crypto.HMACSHA256.regionSlice, Crypto.BlsFp2AddStandard.ARM64.offset]

def invocation {base : Word} (c : Invocation base) {s : Arm64.State} {offset : Nat}
    (i : Fin 8) (a b : Operand) (go : Entered base c.cpu s ⟨i, .add a b⟩ offset)
    (ctx : Context base c.cpu s) (freshA : Operand.work i ≠ a) (freshB : Operand.work i ≠ b)
    (canA : reduced (read (layout c.cpu) s.mem a))
    (canB : reduced (read (layout c.cpu) s.mem b)) : Call (addBase base) := by
  let l := layout c.cpu
  let dest := Operand.work i
  have leftArea : left s = a.region l := by unfold left; rw [go.argument0 a rfl]; rfl
  have rightArea : right s = b.region l := by unfold right; rw [go.argument1 b rfl]; rfl
  have outArea : dst s = dest.region l := by unfold dst; rw [go.argument2 dest rfl]; rfl
  have valid := valid_layout c
  have room (p : Word) (h : (childFrame s 48).Contains p) : l.child.Contains p :=
    child_frame_inside c go.pointers 48 (by decide) (by decide) p h
  have inside (p : Word) (h : (childFrame s 48).Contains p) : (scope base c.cpu).exclusive p :=
    .inr (child_inside c p (room p h))
  have writ (p : Word) (h : (dest.region l).Contains p) : (scope base c.cpu).exclusive p :=
    writable_op c dest (Operand.work_writable i) p h
  have separate (x : Operand) : (childFrame s 48).Disjoint (x.region l) :=
    fun p hit => Operand.outsideChild valid x hit.2 (room p hit.1)
  refine {
    cpu := s
    pc := go.pc
    live := go.live
    wrapperLoaded := ctx.loaded (.add .wrapper)
    scalarLoaded := ctx.loaded (.add .scalar)
    alignedCode := by
      unfold addBase childBase
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, c.alignedPC]
      decide +kernel
    alignedReturn := go.linkAligned
    alignedSP := work_aligned c go.pointers
    alignedLeft := by rw [leftArea]; exact address_aligned c a
    alignedRight := by rw [rightArea]; exact address_aligned c b
    alignedOut := by rw [outArea]; exact address_aligned c dest
    alignedPool := by rw [pool_link]; exact c.squarePoolAligned .add
    wrapperExtent := c.validCode (.add .wrapper)
    scalarExtent := c.validCode (.add .scalar)
    stackExtent := child_frame_valid c go.pointers 48 (by decide) (by decide)
    stackNoWrap := Nat.le_trans (by decide : 48 ≤ 1168) (nested_space c go.pointers)
    leftExtent := leftArea.symm ▸ a.valid valid
    rightExtent := rightArea.symm ▸ b.valid valid
    dstExtent := outArea.symm ▸ dest.valid valid
    poolExtent := by rw [pool_link]; exact c.squarePoolValid .add
    outputLeft := by rw [outArea,leftArea]; exact Operand.disjoint valid freshA
    outputRight := by rw [outArea,rightArea]; exact Operand.disjoint valid freshB
    outputWrapper := by rw [outArea]; exact fun p h => c.noCodeWrite p (writ p h.1) ⟨.add .wrapper, h.2⟩
    outputScalar := by rw [outArea]; exact fun p h => c.noCodeWrite p (writ p h.1) ⟨.add .scalar, h.2⟩
    outputPool := by rw [outArea,pool_link]; exact fun p h =>
      c.noConstantWrite p (writ p h.1) (square_pool_held base .add p h.2)
    stackLeft := by rw [leftArea]; exact separate a
    stackRight := by rw [rightArea]; exact separate b
    stackDst := by rw [outArea]; exact separate dest
    stackWrapper := fun p h => c.noCodeWrite p (inside p h.1) ⟨.add .wrapper, h.2⟩
    stackScalar := fun p h => c.noCodeWrite p (inside p h.1) ⟨.add .scalar, h.2⟩
    stackPool := by rw [pool_link]; exact fun p h =>
      c.noConstantWrite p (inside p h.1) (square_pool_held base .add p h.2)
    readLeft := by rw [leftArea]; exact ctx.readOperand c a
    readRight := by rw [rightArea]; exact ctx.readOperand c b
    readPool := by rw [pool_link]; exact fun p h => ctx.read p (c.readConstants p (square_pool_held base .add p h))
    readFrame := fun p h => ctx.read p (c.readStack p (child_inside c p (room p h)))
    writeFrame := fun p h => ctx.write p (c.writeStack p (child_inside c p (room p h)))
    writeOut := by rw [outArea]; exact ctx.writeOperand c dest (Operand.work_writable i)
    modulusMatches := by rw [pool_link]; exact current_modulus c ctx .add
    canonicalLeft := ?_
    canonicalRight := ?_ }
  · intro hi
    cases hi
    · rw [(lanes _).1, leftArea]; exact canA.1
    · rw [(lanes _).2, leftArea]; exact canA.2
  · intro hi
    cases hi
    · rw [(lanes _).1, rightArea]; exact canB.1
    · rw [(lanes _).2, rightArea]; exact canB.2

theorem execution {base : Word} (c : Invocation base) {s : Arm64.State} {offset : Nat}
    (i : Fin 8) (a b : Operand) (go : Entered base c.cpu s ⟨i, .add a b⟩ offset)
    (ctx : Context base c.cpu s) (freshA : Operand.work i ≠ a) (freshB : Operand.work i ≠ b)
    (canA : reduced (read (layout c.cpu) s.mem a))
    (canB : reduced (read (layout c.cpu) s.mem b)) :
    let out := finish (addBase base) s
    ∃ r : Routes (invocation c i a b go ctx freshA freshB canA canB),
      ChildResult base c.cpu s out ⟨i, .add a b⟩ r.observations := by
  let child := invocation c i a b go ctx freshA freshB canA canB
  have cpu : child.cpu = s := rfl
  let out := finish (addBase base) s
  obtain ⟨routes, path⟩ := run child
  obtain ⟨live, returned, stack, _⟩ := result_state child routes.lowReady routes.highReady
  have dstReg := go.argument2 (.work i) rfl
  have leftReg := go.argument0 a rfl
  have rightReg := go.argument1 b rfl
  have outside (p : Word) (apart : ¬(layout c.cpu).child.Contains p)
      (other : ¬((Operand.work i).region (layout c.cpu)).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply outside_result child routes.lowReady routes.highReady p
    · simpa only [dst, cpu, dstReg, Operand.region, Crypto.BlsFp6Neg.fp2Region] using other
    · exact fun hit => apart (child_frame_inside c go.pointers 48 (by decide) (by decide) p hit)
  refine ⟨routes, embed_add (by simpa only [cpu] using path), ⟨?_, fun op ne =>
    preserves_read (valid_layout c) ne.symm outside⟩, outside,
    (by simpa only [cpu] using returned), (by simpa only [cpu] using live),
    (by simpa only [cpu] using stack), keep_platform (by simpa only [cpu] using preserved child routes.lowReady routes.highReady)⟩
  have underlying : values out.mem (dst s) =
      Crypto.BlsFp2Add.reference (memInput left s) (memInput right s) := by
    have laneValue (hi : Bool) := congrArg Crypto.BlsFpNeg.Words.value
      (output_word child routes.lowReady routes.highReady hi)
    apply Prod.ext
    · exact (laneValue false).trans (Crypto.BlsFpAdd.residues_reference _ _
        (child.canonicalLeft false) (child.canonicalRight false))
    · exact (laneValue true).trans (Crypto.BlsFpAdd.residues_reference _ _
        (child.canonicalLeft true) (child.canonicalRight true))
  unfold values memInput at underlying
  rw [(lanes _).1, (lanes _).2, (lanes _).1, (lanes _).2, (lanes _).1, (lanes _).2] at underlying
  simpa only [dst, left, right, dstReg, leftReg, rightReg, read, Operation.concrete,
    readFp2, Crypto.BlsFp6Mul.add, Crypto.BlsFp2Add.reference,
    Crypto.BlsFpAdd.reference, Crypto.BlsFpNeg.ofLE_words, Crypto.BlsFp2Add.Coefficients.values] using underlying

end add

namespace sub

open Crypto.BlsFp2SubStandard.ARM64
  (Call Routes wrapper scalar frame left right dst lane wrapperRegion scalarRegion pool finish
    values memInput run output_word answer result_state preserved outside_result)

def subBase (base : Word) := childBase base arm64SubDelta

private theorem pool_link (base : Word) : pool (subBase base) = squarePool base .subtract := by
  unfold pool subBase squarePool squareBase childBase Crypto.BlsFp2SubStandard.ARM64.scalarBase
    Crypto.BlsFp2SquareStandard.ARM64.constants Crypto.BlsFpSub.ARM64.Standard.modulusRegion
  simp only [BitVec.add_assoc]
  rfl

private theorem lanes (r : Region) :
    (lane r false).base = r.base ∧ (lane r true).base = r.base + 48#64 := by
  simp [lane, Crypto.HMACSHA256.regionSlice, Crypto.BlsFp2SubStandard.ARM64.offset]

def invocation {base : Word} (c : Invocation base) {s : Arm64.State} {offset : Nat}
    (i : Fin 8) (a b : Operand) (go : Entered base c.cpu s ⟨i, .subtract a b⟩ offset)
    (ctx : Context base c.cpu s) (freshA : Operand.work i ≠ a) (freshB : Operand.work i ≠ b)
    (canA : reduced (read (layout c.cpu) s.mem a))
    (canB : reduced (read (layout c.cpu) s.mem b)) : Call (subBase base) := by
  let l := layout c.cpu
  let dest := Operand.work i
  have leftArea : left s = a.region l := by unfold left; rw [go.argument0 a rfl]; rfl
  have rightArea : right s = b.region l := by unfold right; rw [go.argument1 b rfl]; rfl
  have outArea : dst s = dest.region l := by unfold dst; rw [go.argument2 dest rfl]; rfl
  have valid := valid_layout c
  have room (p : Word) (h : (childFrame s 48).Contains p) : l.child.Contains p :=
    child_frame_inside c go.pointers 48 (by decide) (by decide) p h
  have inside (p : Word) (h : (childFrame s 48).Contains p) : (scope base c.cpu).exclusive p :=
    .inr (child_inside c p (room p h))
  have writ (p : Word) (h : (dest.region l).Contains p) : (scope base c.cpu).exclusive p :=
    writable_op c dest (Operand.work_writable i) p h
  have separate (x : Operand) : (childFrame s 48).Disjoint (x.region l) :=
    fun p hit => Operand.outsideChild valid x hit.2 (room p hit.1)
  refine {
    cpu := s
    pc := go.pc
    live := go.live
    wrapperLoaded := ctx.loaded (.subtract .wrapper)
    scalarLoaded := ctx.loaded (.subtract .scalar)
    alignedCode := by
      unfold subBase childBase
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, c.alignedPC]
      decide +kernel
    alignedReturn := go.linkAligned
    alignedSP := work_aligned c go.pointers
    alignedLeft := by rw [leftArea]; exact address_aligned c a
    alignedRight := by rw [rightArea]; exact address_aligned c b
    alignedOut := by rw [outArea]; exact address_aligned c dest
    alignedPool := by rw [pool_link]; exact c.squarePoolAligned .subtract
    wrapperExtent := c.validCode (.subtract .wrapper)
    scalarExtent := c.validCode (.subtract .scalar)
    stackExtent := child_frame_valid c go.pointers 48 (by decide) (by decide)
    stackNoWrap := Nat.le_trans (by decide : 48 ≤ 1168) (nested_space c go.pointers)
    leftExtent := leftArea.symm ▸ a.valid valid
    rightExtent := rightArea.symm ▸ b.valid valid
    dstExtent := outArea.symm ▸ dest.valid valid
    poolExtent := by rw [pool_link]; exact c.squarePoolValid .subtract
    outputLeft := by rw [outArea,leftArea]; exact Operand.disjoint valid freshA
    outputRight := by rw [outArea,rightArea]; exact Operand.disjoint valid freshB
    outputWrapper := by rw [outArea]; exact fun p h => c.noCodeWrite p (writ p h.1) ⟨.subtract .wrapper, h.2⟩
    outputScalar := by rw [outArea]; exact fun p h => c.noCodeWrite p (writ p h.1) ⟨.subtract .scalar, h.2⟩
    outputPool := by rw [outArea,pool_link]; exact fun p h =>
      c.noConstantWrite p (writ p h.1) (square_pool_held base .subtract p h.2)
    stackLeft := by rw [leftArea]; exact separate a
    stackRight := by rw [rightArea]; exact separate b
    stackDst := by rw [outArea]; exact separate dest
    stackWrapper := fun p h => c.noCodeWrite p (inside p h.1) ⟨.subtract .wrapper, h.2⟩
    stackScalar := fun p h => c.noCodeWrite p (inside p h.1) ⟨.subtract .scalar, h.2⟩
    stackPool := by rw [pool_link]; exact fun p h =>
      c.noConstantWrite p (inside p h.1) (square_pool_held base .subtract p h.2)
    readLeft := by rw [leftArea]; exact ctx.readOperand c a
    readRight := by rw [rightArea]; exact ctx.readOperand c b
    readPool := by rw [pool_link]; exact fun p h => ctx.read p (c.readConstants p (square_pool_held base .subtract p h))
    readFrame := fun p h => ctx.read p (c.readStack p (child_inside c p (room p h)))
    writeFrame := fun p h => ctx.write p (c.writeStack p (child_inside c p (room p h)))
    writeOut := by rw [outArea]; exact ctx.writeOperand c dest (Operand.work_writable i)
    modulusMatches := by rw [pool_link]; exact current_modulus c ctx .subtract
    canonicalLeft := ?_
    canonicalRight := ?_ }
  · intro hi
    cases hi
    · rw [(lanes _).1, leftArea]; exact canA.1
    · rw [(lanes _).2, leftArea]; exact canA.2
  · intro hi
    cases hi
    · rw [(lanes _).1, rightArea]; exact canB.1
    · rw [(lanes _).2, rightArea]; exact canB.2

theorem execution {base : Word} (c : Invocation base) {s : Arm64.State} {offset : Nat}
    (i : Fin 8) (a b : Operand) (go : Entered base c.cpu s ⟨i, .subtract a b⟩ offset)
    (ctx : Context base c.cpu s) (freshA : Operand.work i ≠ a) (freshB : Operand.work i ≠ b)
    (canA : reduced (read (layout c.cpu) s.mem a))
    (canB : reduced (read (layout c.cpu) s.mem b)) :
    let out := finish (subBase base) s
    ∃ r : Routes (invocation c i a b go ctx freshA freshB canA canB),
      ChildResult base c.cpu s out ⟨i, .subtract a b⟩ r.observations := by
  let child := invocation c i a b go ctx freshA freshB canA canB
  have cpu : child.cpu = s := rfl
  let out := finish (subBase base) s
  obtain ⟨routes, path⟩ := run child
  obtain ⟨live, returned, stack, _⟩ := result_state child routes.lowReady routes.highReady
  have dstReg := go.argument2 (.work i) rfl
  have leftReg := go.argument0 a rfl
  have rightReg := go.argument1 b rfl
  have outside (p : Word) (apart : ¬(layout c.cpu).child.Contains p)
      (other : ¬((Operand.work i).region (layout c.cpu)).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply outside_result child routes.lowReady routes.highReady p
    · simpa only [dst, cpu, dstReg, Operand.region, Crypto.BlsFp6Neg.fp2Region] using other
    · exact fun hit => apart (child_frame_inside c go.pointers 48 (by decide) (by decide) p hit)
  refine ⟨routes, embed_subtract (by simpa only [cpu] using path), ⟨?_, fun op ne =>
    preserves_read (valid_layout c) ne.symm outside⟩, outside,
    (by simpa only [cpu] using returned), (by simpa only [cpu] using live),
    (by simpa only [cpu] using stack), keep_platform (by simpa only [cpu] using preserved child routes.lowReady routes.highReady)⟩
  have underlying : values out.mem (dst s) =
      Crypto.BlsFp2Sub.reference (memInput left s) (memInput right s) := by
    have laneValue (hi : Bool) := congrArg Crypto.BlsFpNeg.Words.value
      (output_word child routes.lowReady routes.highReady hi)
    apply Prod.ext
    · exact (laneValue false).trans (Crypto.BlsFpSub.residues_reference _ _
        (child.canonicalLeft false) (child.canonicalRight false))
    · exact (laneValue true).trans (Crypto.BlsFpSub.residues_reference _ _
        (child.canonicalLeft true) (child.canonicalRight true))
  unfold values memInput at underlying
  rw [(lanes _).1, (lanes _).2, (lanes _).1, (lanes _).2, (lanes _).1, (lanes _).2] at underlying
  simpa only [dst, left, right, dstReg, leftReg, rightReg, read, Operation.concrete,
    readFp2, Crypto.BlsFp6Mul.subtract, Crypto.BlsFp2Sub.reference,
    Crypto.BlsFpSub.reference, Crypto.BlsFpNeg.ofLE_words, Crypto.BlsFp2Add.Coefficients.values] using underlying

end sub

end Crypto.BlsFp6Inverse.ARM64
