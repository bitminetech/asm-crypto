import Proofs.BlsFp12CyclotomicSquareStandard.ARMAddSubAccess
import Proofs.BlsFp2MulNrStandard.ARMResult

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Crypto.BlsFp12CyclotomicSquareStandard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (reduced)
namespace nr

open Crypto.BlsFp2MulNrStandard.ARM64
  (Call Routes wrapper scalar frame left right dst lane wrapperRegion scalarRegion pool finish
    values memInput run output_word answer result_state preserved outside_result)

def nrBase (base : Word) := childBase base arm64NonresidueDelta

def op (hi : Bool) : ScalarOp := if hi then .add else .subtract

private theorem pool_link (base : Word) (hi : Bool) :
    pool (nrBase base) hi = scalarPool base (op hi) := by
  cases hi <;> simp only [pool, nrBase, scalarPool, Crypto.BlsFp2AddStandard.ARM64.pool, Crypto.BlsFp2SubStandard.ARM64.pool, childBase, op, Bool.false_eq_true,
    if_false, if_true, Crypto.BlsFp2MulNrStandard.ARM64.scalarBase, Crypto.BlsFp2MulNrStandard.ARM64.scalarDelta,
    Crypto.BlsFp2AddStandard.ARM64.scalarBase, Crypto.BlsFp2SubStandard.ARM64.scalarBase, Crypto.BlsFpAdd.ARM64.Standard.modulusRegion,
    Crypto.BlsFpSub.ARM64.Standard.modulusRegion, BitVec.add_assoc] <;> rfl

private theorem lanes (r : Region) :
    (lane r false).base = r.base ∧ (lane r true).base = r.base + 48#64 := by
  simp [lane, Crypto.HMACSHA256.regionSlice, Crypto.BlsFp2MulNrStandard.ARM64.offset]

def invocation {base : Word} (c : Invocation base) {s : Arm64.State} {offset : Nat}
    (i : Fin 11) (a : Operand) (go : Entered base c.cpu s ⟨i, .nonresidue a⟩ offset)
    (ctx : Context base c.cpu s) (freshA : Operand.work i ≠ a)
    (canA : reduced (read (layout c.cpu) s.mem a)) : Call (nrBase base) := by
  let l := layout c.cpu
  let dest := Operand.work i
  have leftArea : left s = a.region l := by unfold left; rw [go.argument0 a rfl]; rfl
  have rightArea : right s = a.region l := leftArea
  have outArea : dst s = dest.region l := by unfold dst; rw [go.argument1 dest rfl]; rfl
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
    wrapperLoaded := ctx.loaded (.nonresidue .wrapper)
    scalarLoaded := by intro hi; cases hi; exact ctx.loaded (.nonresidue .sub); exact ctx.loaded (.nonresidue .add)
    alignedCode := by
      unfold nrBase childBase
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, c.alignedPC]
      decide +kernel
    alignedReturn := go.linkAligned
    alignedSP := work_aligned c go.pointers
    alignedLeft := by rw [leftArea]; exact address_aligned c a
    alignedRight := by rw [rightArea]; exact address_aligned c a
    alignedOut := by rw [outArea]; exact address_aligned c dest
    alignedPool := by intro hi; rw [pool_link]; exact c.scalarPoolAligned (op hi)
    wrapperExtent := c.validCode (.nonresidue .wrapper)
    scalarExtent := by intro hi; cases hi; exact c.validCode (.nonresidue .sub); exact c.validCode (.nonresidue .add)
    stackExtent := child_frame_valid c go.pointers 48 (by decide) (by decide)
    stackNoWrap := Nat.le_trans (by decide : 48 ≤ 1168) (nested_space c go.pointers)
    leftExtent := leftArea.symm ▸ a.valid valid
    rightExtent := rightArea.symm ▸ a.valid valid
    dstExtent := outArea.symm ▸ dest.valid valid
    poolExtent := by intro hi; rw [pool_link]; exact c.scalarPoolValid (op hi)
    outputLeft := by rw [outArea,leftArea]; exact Operand.disjoint valid freshA
    outputRight := by rw [outArea,rightArea]; exact Operand.disjoint valid freshA
    outputWrapper := by rw [outArea]; exact fun p h => c.noCodeWrite p (writ p h.1) ⟨.nonresidue .wrapper, h.2⟩
    outputScalar := by
      intro hi
      rw [outArea]
      cases hi
      · exact fun p h => c.noCodeWrite p (writ p h.1) ⟨.nonresidue .sub, h.2⟩
      · exact fun p h => c.noCodeWrite p (writ p h.1) ⟨.nonresidue .add, h.2⟩
    outputPool := by intro hi; rw [outArea,pool_link]; exact fun p h =>
      c.noConstantWrite p (writ p h.1) (scalar_pool_held base (op hi) p h.2)
    stackLeft := by rw [leftArea]; exact separate a
    stackRight := by rw [rightArea]; exact separate a
    stackDst := by rw [outArea]; exact separate dest
    stackWrapper := fun p h => c.noCodeWrite p (inside p h.1) ⟨.nonresidue .wrapper, h.2⟩
    stackScalar := by
      intro hi
      cases hi
      · exact fun p h => c.noCodeWrite p (inside p h.1) ⟨.nonresidue .sub, h.2⟩
      · exact fun p h => c.noCodeWrite p (inside p h.1) ⟨.nonresidue .add, h.2⟩
    stackPool := by intro hi; rw [pool_link]; exact fun p h =>
      c.noConstantWrite p (inside p h.1) (scalar_pool_held base (op hi) p h.2)
    readLeft := by rw [leftArea]; exact ctx.readOperand c a
    readRight := by rw [rightArea]; exact ctx.readOperand c a
    readPool := by intro hi; rw [pool_link]; exact fun p h => ctx.read p (c.readConstants p (scalar_pool_held base (op hi) p h))
    readFrame := fun p h => ctx.read p (c.readStack p (child_inside c p (room p h)))
    writeFrame := fun p h => ctx.write p (c.writeStack p (child_inside c p (room p h)))
    writeOut := by rw [outArea]; exact ctx.writeOperand c dest (Operand.work_writable i)
    modulusMatches := by intro hi; rw [pool_link]; exact current_modulus c ctx (op hi)
    canonicalLeft := ?_
    canonicalRight := ?_ }
  · intro hi
    cases hi
    · rw [(lanes _).1, leftArea]; exact canA.1
    · rw [(lanes _).2, leftArea]; exact canA.2
  · intro hi
    cases hi
    · rw [(lanes _).1, rightArea]; exact canA.1
    · rw [(lanes _).2, rightArea]; exact canA.2

theorem execution {base : Word} (c : Invocation base) {s : Arm64.State} {offset : Nat}
    (i : Fin 11) (a : Operand) (go : Entered base c.cpu s ⟨i, .nonresidue a⟩ offset)
    (ctx : Context base c.cpu s) (freshA : Operand.work i ≠ a)
    (canA : reduced (read (layout c.cpu) s.mem a)) :
    let out := finish (nrBase base) s
    ∃ r : Routes (invocation c i a go ctx freshA canA),
      ChildResult base c.cpu s out ⟨i, .nonresidue a⟩ r.observations := by
  let child := invocation c i a go ctx freshA canA
  have cpu : child.cpu = s := rfl
  let out := finish (nrBase base) s
  obtain ⟨routes, path⟩ := run child
  obtain ⟨live, returned, stack, _⟩ := result_state child routes.lowReady routes.highReady
  have dstReg := go.argument1 (.work i) rfl
  have leftReg := go.argument0 a rfl
  have outside (p : Word) (apart : ¬(layout c.cpu).child.Contains p)
      (other : ¬((Operand.work i).region (layout c.cpu)).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply outside_result child routes.lowReady routes.highReady p
    · simpa only [dst, cpu, dstReg, Operand.region, Crypto.BlsFp6Neg.fp2Region] using other
    · exact fun hit => apart (child_frame_inside c go.pointers 48 (by decide) (by decide) p hit)
  refine ⟨routes, embed_nonresidue (by simpa only [cpu] using path), ⟨?_, fun op ne =>
    preserves_read (valid_layout c) ne.symm outside⟩, outside,
    (by simpa only [cpu] using returned), (by simpa only [cpu] using live),
    (by simpa only [cpu] using stack), keep_platform (by simpa only [cpu] using preserved child routes.lowReady routes.highReady)⟩
  have underlying : values out.mem (dst s) =
      Crypto.BlsFp2MulNr.reference (memInput left s) := by
    have laneValue (hi : Bool) := congrArg Crypto.BlsFpNeg.Words.value
      (output_word child routes.lowReady routes.highReady hi)
    apply Prod.ext
    · exact (laneValue false).trans (Crypto.BlsFpSub.residues_reference _ _
        (child.canonicalLeft false) (child.canonicalLeft true))
    · exact (laneValue true).trans (Crypto.BlsFpAdd.residues_reference _ _
        (child.canonicalLeft false) (child.canonicalLeft true))
  unfold values memInput at underlying
  rw [(lanes _).1, (lanes _).2, (lanes _).1, (lanes _).2] at underlying
  simpa only [dst, left, dstReg, leftReg, read, Operation.concrete, readFp2,
    Crypto.BlsFp6Mul.nonresidue, Crypto.BlsFp2MulNr.reference, Crypto.BlsFpNeg.ofLE_words,
    Crypto.BlsFp2Add.Coefficients.values] using underlying

end nr

end Crypto.BlsFp12CyclotomicSquareStandard.ARM64
