import Proofs.BlsG2Add.ARMWindows
import Proofs.BlsFp2AddStandard.ARMResult
import Proofs.BlsFp2SubStandard.ARMResult
import Proofs.BlsFp6Mul.ARMAddSub

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2Add.ARM64

open Crypto.BlsG2Double (Callee residue pointRegion)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

private def binaryFrame (s : Arm64.State) : Region := ⟨s.sp - 48#64, 48⟩

private theorem binary_frame {base : Word} (c : Invocation base) {s : Arm64.State}
    (stack : s.sp = (layout c.cpu).work) :
    binaryFrame s = slice (layout c.cpu).spill 336 48 := by
  unfold binaryFrame slice
  rw [stack]
  congr 1
  unfold layout
  bv_omega

private theorem binary_inside {base : Word} (c : Invocation base) {s : Arm64.State}
    (stack : s.sp = (layout c.cpu).work) (p : Word) :
    (binaryFrame s).Contains p → (layout c.cpu).spill.Contains p := by
  rw [binary_frame c stack]
  exact slice_inside _ _ _ (spill_valid c) (by change 384 ≤ 384; decide) (by decide) p

private theorem child_stack_room {base : Word} (c : Invocation base) {s : Arm64.State}
    (stack : s.sp = (layout c.cpu).work) : 48 ≤ s.sp.toNat := by
  have valid := c.stackValid
  change (c.cpu.sp - 2592#64).toNat + 2592 ≤ 2^64 at valid
  have off : (c.cpu.sp - 1536#64).toNat = (c.cpu.sp - 2592#64).toNat + 1056 := by
    rw [show c.cpu.sp - 1536#64 = c.cpu.sp - 2592#64 + 1056#64 by bv_omega, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change (c.cpu.sp - 2592#64).toNat + 1056 < 2^64; omega)
  have room : (c.cpu.sp - 1536#64).toNat + 384 < 2^64 := by omega
  rw [stack]
  change (48 ≤ (c.cpu.sp - 1152#64).toNat)
  rw [show c.cpu.sp - 1152#64 = (c.cpu.sp - 1536#64) + 384#64 by bv_omega,
    BitVec.toNat_add]
  change 48 ≤ ((c.cpu.sp - 1536#64).toNat + 384) % 2^64
  rw [Nat.mod_eq_of_lt room]
  omega

private theorem aligned_offset (base offset : Word) (baseAligned : base.toNat % 8 = 0)
    (offsetAligned : offset.toNat % 8 = 0) : (base + offset).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, baseAligned, offsetAligned]

private theorem keep_platform {s t : Arm64.State} (frame : RegisterFrame nativeSaved s t) :
    RegisterFrame keepPlatform s t := by
  refine ⟨?_, frame.vectors, frame.fpsr, frame.threadPointer⟩
  intro register saved
  apply frame.regs register
  have bound : 18 ≤ register.toNat ∧ register.toNat ≤ 29 := by
    simpa [keepPlatform] using saved
  simpa [nativeSaved] using And.intro bound.1 (show register.toNat ≤ 30 by omega)

namespace add

open Crypto.BlsFp2AddStandard.ARM64
  (Call Routes wrapper scalar frame left right dst lane wrapperRegion scalarRegion pool finish
    values memInput run output_word answer result_state preserved outside_result)

private theorem scalar_link (base : Word) :
    Crypto.BlsFp2AddStandard.ARM64.scalarBase (BlsG2Double.ARM64.addBase (doubleBase base)) =
      BlsG2Double.ARM64.squareBase (doubleBase base) + BitVec.ofInt 64 Crypto.BlsFp2SquareStandard.Image.arm64AddDelta := by
  simp only [BlsG2Double.ARM64.addBase, BlsG2Double.ARM64.squareBase, Crypto.BlsFp2AddStandard.ARM64.scalarBase, BitVec.add_assoc]
  rfl

private theorem pool_link (base : Word) : pool (BlsG2Double.ARM64.addBase (doubleBase base)) = squarePool base .add := by
  change Crypto.BlsFpAdd.ARM64.Standard.modulusRegion
    (Crypto.BlsFp2AddStandard.ARM64.scalarBase (BlsG2Double.ARM64.addBase (doubleBase base))) =
    Crypto.BlsFpAdd.ARM64.Standard.modulusRegion
      (BlsG2Double.ARM64.squareBase (doubleBase base) + BitVec.ofInt 64 Crypto.BlsFp2SquareStandard.Image.arm64AddDelta)
  rw [scalar_link]

private theorem lanes (r : Region) :
    (lane r false).base = r.base ∧ (lane r true).base = r.base + 48#64 := by
  simp [lane, Crypto.HMACSHA256.regionSlice, Crypto.BlsFp2AddStandard.ARM64.offset]

def invocation {base : Word} (c : Invocation base) {s : Arm64.State}
    (i : Fin 11) (a b : Operand) (placed : ImagesLoaded base s) (ctx : Context base c.cpu s)
    (go : AtChild base (layout c.cpu) ⟨.add, i, a, b⟩ s)
    (fresh : (⟨.add, i, a, b⟩ : Stage).fresh)
    (canA : reduced (operandValue (layout c.cpu) s.mem a))
    (canB : reduced (operandValue (layout c.cpu) s.mem b)) : Call (BlsG2Double.ARM64.addBase (doubleBase base)) := by
  have dstReg : s.readReg64 .x2 = (workSlot (layout c.cpu) i).base := go.output
  have rightReg : s.readReg64 .x1 = (operandRegion (layout c.cpu) b).base :=
    go.right (by simp [Stage.callee])
  have outArea : dst s = workSlot (layout c.cpu) i := by
    unfold dst
    rw [dstReg]
    rfl
  have leftArea : left s = operandRegion (layout c.cpu) a := by
    unfold left
    rw [go.left]
    cases a <;> rfl
  have rightArea : right s = operandRegion (layout c.cpu) b := by
    unfold right
    rw [rightReg]
    cases b <;> rfl
  have room := binary_inside c go.pointers.work
  have frameEq : frame s = binaryFrame s := rfl
  have poolAligned : (pool (BlsG2Double.ARM64.addBase (doubleBase base))).base.toNat % 8 = 0 := by
    rw [pool_link]
    change (BlsG2Double.ARM64.squareBase (doubleBase base) + BitVec.ofInt 64 Crypto.BlsFp2SquareStandard.Image.arm64AddDelta +
      BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.arm64ModulusOffset).toNat % 8 = 0
    simp only [BlsG2Double.ARM64.squareBase, BitVec.add_assoc]
    exact aligned_offset (doubleBase base) _ (aligned_offset base _ c.alignedBase (by decide)) (by decide)
  have entryAligned : (BlsG2Double.ARM64.addBase (doubleBase base)).toNat % 8 = 0 := by
    unfold BlsG2Double.ARM64.addBase
    exact aligned_offset (doubleBase base) _ (aligned_offset base _ c.alignedBase (by decide)) (by decide)
  refine {
    cpu := s
    pc := go.pc
    live := go.running
    wrapperLoaded := placed (.child .add)
    scalarLoaded := by
      unfold scalar
      rw [scalar_link]
      exact placed (.child .squareAdd)
    alignedCode := by omega
    alignedReturn := go.link
    alignedSP := by
      rw [Arm64.State.spAligned, go.pointers.work]
      exact beq_iff_eq.mpr (aligned_sub _ _ (beq_iff_eq.mp c.aligned) (by decide))
    alignedLeft := by rw [leftArea]; exact area_aligned c a
    alignedRight := by rw [rightArea]; exact area_aligned c b
    alignedOut := by rw [outArea]; exact area_aligned c (.temporary i)
    alignedPool := poolAligned
    wrapperExtent := c.codeValid (.child .add)
    scalarExtent := by
      unfold scalarRegion
      rw [scalar_link]
      exact c.codeValid (.child .squareAdd)
    stackExtent := by
      rw [frameEq, binary_frame c go.pointers.work]
      exact slice_valid _ _ _ (spill_valid c) (by change 384 ≤ 384; decide) (by decide)
    stackNoWrap := child_stack_room c go.pointers.work
    leftExtent := leftArea.symm ▸ operand_valid c a
    rightExtent := rightArea.symm ▸ operand_valid c b
    dstExtent := outArea.symm ▸ workSlot_valid (layout_valid c) i
    poolExtent := (pool_link base).symm ▸ c.squarePoolValid .add
    outputLeft := by rw [outArea, leftArea]; exact area_separate c i a fresh.1
    outputRight := by rw [outArea, rightArea]; exact area_separate c i b fresh.2
    outputWrapper := by rw [outArea]; exact result_code c i (.child .add)
    outputScalar := by
      rw [outArea]
      unfold scalarRegion
      rw [scalar_link]
      exact result_code c i (.child .squareAdd)
    outputPool := by
      rw [outArea, pool_link]
      exact fun p hit => c.stackSquarePool .add p
        ⟨work_inside c p (workSlot_inside (layout_valid c) i p hit.1), hit.2⟩
    stackLeft := by rw [leftArea]; exact fun p hit => operand_spill c a p ⟨room p hit.1, hit.2⟩
    stackRight := by rw [rightArea]; exact fun p hit => operand_spill c b p ⟨room p hit.1, hit.2⟩
    stackDst := by rw [outArea]; exact fun p hit => operand_spill c (.temporary i) p ⟨room p hit.1, hit.2⟩
    stackWrapper := fun p hit => c.stackCode (.child .add) p ⟨spill_inside c p (room p hit.1), hit.2⟩
    stackScalar := by
      unfold scalarRegion
      rw [scalar_link]
      exact fun p hit => c.stackCode (.child .squareAdd) p ⟨spill_inside c p (room p hit.1), hit.2⟩
    stackPool := by rw [pool_link]; exact fun p hit => c.stackSquarePool .add p ⟨spill_inside c p (room p hit.1), hit.2⟩
    readLeft := by rw [leftArea]; exact area_read c ctx a
    readRight := by rw [rightArea]; exact area_read c ctx b
    readPool := by rw [pool_link]; exact fun p h => ctx.readable p 1 (c.readSquarePool .add p h)
    readFrame := fun p h => ctx.readable p 1 (c.readStack p (spill_inside c p (room p h)))
    writeFrame := fun p h => ctx.writable p 1 (c.writeStack p (spill_inside c p (room p h)))
    writeOut := by rw [outArea]; exact area_write c ctx i
    modulusMatches := by rw [pool_link]; exact ctx.squareModulus .add
    canonicalLeft := ?_
    canonicalRight := ?_
  }
  · intro hi
    cases hi
    · rw [(lanes _).1, leftArea]; exact canA.1
    · rw [(lanes _).2, leftArea]; exact canA.2
  · intro hi
    cases hi
    · rw [(lanes _).1, rightArea]; exact canB.1
    · rw [(lanes _).2, rightArea]; exact canB.2

theorem execution {base : Word} (c : Invocation base) {s : Arm64.State}
    (i : Fin 11) (a b : Operand) (placed : ImagesLoaded base s) (ctx : Context base c.cpu s)
    (go : AtChild base (layout c.cpu) ⟨.add, i, a, b⟩ s)
    (fresh : (⟨.add, i, a, b⟩ : Stage).fresh)
    (canA : reduced (operandValue (layout c.cpu) s.mem a))
    (canB : reduced (operandValue (layout c.cpu) s.mem b)) :
    let out := finish (BlsG2Double.ARM64.addBase (doubleBase base)) s
    ∃ r : Routes (invocation c i a b placed ctx go fresh canA canB),
      LinkedExecution base s r.observations out ∧
      StageEffect (layout c.cpu) ⟨.add, i, a, b⟩ s.mem out.mem ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧
      out.sp = s.sp ∧ RegisterFrame keepPlatform s out := by
  let child := invocation c i a b placed ctx go fresh canA canB
  have cpu : child.cpu = s := rfl
  let out := finish (BlsG2Double.ARM64.addBase (doubleBase base)) s
  obtain ⟨routes, path⟩ := run child
  obtain ⟨live, returned, stack, _⟩ := result_state child routes.lowReady routes.highReady
  refine ⟨routes, lift_child (BlsG2Double.ARM64.lift_add (by simpa only [cpu] using path)), ⟨?_, ?_⟩,
    (by simpa only [cpu] using returned), (by simpa only [cpu] using live),
    (by simpa only [cpu] using stack), ?_⟩
  rotate_left 2
  · exact keep_platform (by simpa only [cpu] using preserved child routes.lowReady routes.highReady)
  · have dstReg : s.readReg64 .x2 = (workSlot (layout c.cpu) i).base := go.output
    have rightReg : s.readReg64 .x1 = (operandRegion (layout c.cpu) b).base :=
      go.right (by simp [Stage.callee])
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
    simpa only [dst, left, right, dstReg, go.left, rightReg, temporaryValue, operandValue,
      readFp2, residue, Crypto.BlsFp6Mul.add, Crypto.BlsFp2Add.reference,
      Crypto.BlsFpAdd.reference, Crypto.BlsFpNeg.ofLE_words, Crypto.BlsFp2Add.Coefficients.values] using underlying
  · intro p outsideSpill outsideOut
    apply outside_result child routes.lowReady routes.highReady p
    · intro hit
      have dstReg : s.readReg64 .x2 = (workSlot (layout c.cpu) i).base := go.output
      exact outsideOut (by simpa only [dst, cpu, dstReg] using hit)
    · exact fun hit => outsideSpill (binary_inside c go.pointers.work p hit)

end add

namespace sub

open Crypto.BlsFp2SubStandard.ARM64
  (Call Routes wrapper scalar frame left right dst lane wrapperRegion scalarRegion pool finish
    values memInput run output_word answer result_state preserved outside_result)

private theorem scalar_link (base : Word) :
    Crypto.BlsFp2SubStandard.ARM64.scalarBase (BlsG2Double.ARM64.subBase (doubleBase base)) =
      BlsG2Double.ARM64.squareBase (doubleBase base) + BitVec.ofInt 64 Crypto.BlsFp2SquareStandard.Image.arm64SubDelta := by
  simp only [BlsG2Double.ARM64.subBase, BlsG2Double.ARM64.squareBase, Crypto.BlsFp2SubStandard.ARM64.scalarBase, BitVec.add_assoc]
  rfl

private theorem pool_link (base : Word) : pool (BlsG2Double.ARM64.subBase (doubleBase base)) = squarePool base .subtract := by
  change Crypto.BlsFpSub.ARM64.Standard.modulusRegion
    (Crypto.BlsFp2SubStandard.ARM64.scalarBase (BlsG2Double.ARM64.subBase (doubleBase base))) =
    Crypto.BlsFpSub.ARM64.Standard.modulusRegion
      (BlsG2Double.ARM64.squareBase (doubleBase base) + BitVec.ofInt 64 Crypto.BlsFp2SquareStandard.Image.arm64SubDelta)
  rw [scalar_link]

private theorem lanes (r : Region) :
    (lane r false).base = r.base ∧ (lane r true).base = r.base + 48#64 := by
  simp [lane, Crypto.HMACSHA256.regionSlice, Crypto.BlsFp2SubStandard.ARM64.offset]

def invocation {base : Word} (c : Invocation base) {s : Arm64.State}
    (i : Fin 11) (a b : Operand) (placed : ImagesLoaded base s) (ctx : Context base c.cpu s)
    (go : AtChild base (layout c.cpu) ⟨.sub, i, a, b⟩ s)
    (fresh : (⟨.sub, i, a, b⟩ : Stage).fresh)
    (canA : reduced (operandValue (layout c.cpu) s.mem a))
    (canB : reduced (operandValue (layout c.cpu) s.mem b)) : Call (BlsG2Double.ARM64.subBase (doubleBase base)) := by
  have dstReg : s.readReg64 .x2 = (workSlot (layout c.cpu) i).base := go.output
  have rightReg : s.readReg64 .x1 = (operandRegion (layout c.cpu) b).base :=
    go.right (by simp [Stage.callee])
  have outArea : dst s = workSlot (layout c.cpu) i := by
    unfold dst
    rw [dstReg]
    rfl
  have leftArea : left s = operandRegion (layout c.cpu) a := by
    unfold left
    rw [go.left]
    cases a <;> rfl
  have rightArea : right s = operandRegion (layout c.cpu) b := by
    unfold right
    rw [rightReg]
    cases b <;> rfl
  have room := binary_inside c go.pointers.work
  have frameEq : frame s = binaryFrame s := rfl
  have poolAligned : (pool (BlsG2Double.ARM64.subBase (doubleBase base))).base.toNat % 8 = 0 := by
    rw [pool_link]
    change (BlsG2Double.ARM64.squareBase (doubleBase base) + BitVec.ofInt 64 Crypto.BlsFp2SquareStandard.Image.arm64SubDelta +
      BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.arm64ModulusOffset).toNat % 8 = 0
    simp only [BlsG2Double.ARM64.squareBase, BitVec.add_assoc]
    exact aligned_offset (doubleBase base) _ (aligned_offset base _ c.alignedBase (by decide)) (by decide)
  have entryAligned : (BlsG2Double.ARM64.subBase (doubleBase base)).toNat % 8 = 0 := by
    unfold BlsG2Double.ARM64.subBase
    exact aligned_offset (doubleBase base) _ (aligned_offset base _ c.alignedBase (by decide)) (by decide)
  refine {
    cpu := s
    pc := go.pc
    live := go.running
    wrapperLoaded := placed (.child .sub)
    scalarLoaded := by
      unfold scalar
      rw [scalar_link]
      exact placed (.child .squareSub)
    alignedCode := by omega
    alignedReturn := go.link
    alignedSP := by
      rw [Arm64.State.spAligned, go.pointers.work]
      exact beq_iff_eq.mpr (aligned_sub _ _ (beq_iff_eq.mp c.aligned) (by decide))
    alignedLeft := by rw [leftArea]; exact area_aligned c a
    alignedRight := by rw [rightArea]; exact area_aligned c b
    alignedOut := by rw [outArea]; exact area_aligned c (.temporary i)
    alignedPool := poolAligned
    wrapperExtent := c.codeValid (.child .sub)
    scalarExtent := by
      unfold scalarRegion
      rw [scalar_link]
      exact c.codeValid (.child .squareSub)
    stackExtent := by
      rw [frameEq, binary_frame c go.pointers.work]
      exact slice_valid _ _ _ (spill_valid c) (by change 384 ≤ 384; decide) (by decide)
    stackNoWrap := child_stack_room c go.pointers.work
    leftExtent := leftArea.symm ▸ operand_valid c a
    rightExtent := rightArea.symm ▸ operand_valid c b
    dstExtent := outArea.symm ▸ workSlot_valid (layout_valid c) i
    poolExtent := (pool_link base).symm ▸ c.squarePoolValid .subtract
    outputLeft := by rw [outArea, leftArea]; exact area_separate c i a fresh.1
    outputRight := by rw [outArea, rightArea]; exact area_separate c i b fresh.2
    outputWrapper := by rw [outArea]; exact result_code c i (.child .sub)
    outputScalar := by
      rw [outArea]
      unfold scalarRegion
      rw [scalar_link]
      exact result_code c i (.child .squareSub)
    outputPool := by
      rw [outArea, pool_link]
      exact fun p hit => c.stackSquarePool .subtract p
        ⟨work_inside c p (workSlot_inside (layout_valid c) i p hit.1), hit.2⟩
    stackLeft := by rw [leftArea]; exact fun p hit => operand_spill c a p ⟨room p hit.1, hit.2⟩
    stackRight := by rw [rightArea]; exact fun p hit => operand_spill c b p ⟨room p hit.1, hit.2⟩
    stackDst := by rw [outArea]; exact fun p hit => operand_spill c (.temporary i) p ⟨room p hit.1, hit.2⟩
    stackWrapper := fun p hit => c.stackCode (.child .sub) p ⟨spill_inside c p (room p hit.1), hit.2⟩
    stackScalar := by
      unfold scalarRegion
      rw [scalar_link]
      exact fun p hit => c.stackCode (.child .squareSub) p ⟨spill_inside c p (room p hit.1), hit.2⟩
    stackPool := by rw [pool_link]; exact fun p hit => c.stackSquarePool .subtract p ⟨spill_inside c p (room p hit.1), hit.2⟩
    readLeft := by rw [leftArea]; exact area_read c ctx a
    readRight := by rw [rightArea]; exact area_read c ctx b
    readPool := by rw [pool_link]; exact fun p h => ctx.readable p 1 (c.readSquarePool .subtract p h)
    readFrame := fun p h => ctx.readable p 1 (c.readStack p (spill_inside c p (room p h)))
    writeFrame := fun p h => ctx.writable p 1 (c.writeStack p (spill_inside c p (room p h)))
    writeOut := by rw [outArea]; exact area_write c ctx i
    modulusMatches := by rw [pool_link]; exact ctx.squareModulus .subtract
    canonicalLeft := ?_
    canonicalRight := ?_
  }
  · intro hi
    cases hi
    · rw [(lanes _).1, leftArea]; exact canA.1
    · rw [(lanes _).2, leftArea]; exact canA.2
  · intro hi
    cases hi
    · rw [(lanes _).1, rightArea]; exact canB.1
    · rw [(lanes _).2, rightArea]; exact canB.2

theorem execution {base : Word} (c : Invocation base) {s : Arm64.State}
    (i : Fin 11) (a b : Operand) (placed : ImagesLoaded base s) (ctx : Context base c.cpu s)
    (go : AtChild base (layout c.cpu) ⟨.sub, i, a, b⟩ s)
    (fresh : (⟨.sub, i, a, b⟩ : Stage).fresh)
    (canA : reduced (operandValue (layout c.cpu) s.mem a))
    (canB : reduced (operandValue (layout c.cpu) s.mem b)) :
    let out := finish (BlsG2Double.ARM64.subBase (doubleBase base)) s
    ∃ r : Routes (invocation c i a b placed ctx go fresh canA canB),
      LinkedExecution base s r.observations out ∧
      StageEffect (layout c.cpu) ⟨.sub, i, a, b⟩ s.mem out.mem ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧
      out.sp = s.sp ∧ RegisterFrame keepPlatform s out := by
  let child := invocation c i a b placed ctx go fresh canA canB
  have cpu : child.cpu = s := rfl
  let out := finish (BlsG2Double.ARM64.subBase (doubleBase base)) s
  obtain ⟨routes, path⟩ := run child
  obtain ⟨live, returned, stack, _⟩ := result_state child routes.lowReady routes.highReady
  refine ⟨routes, lift_child (BlsG2Double.ARM64.lift_sub (by simpa only [cpu] using path)), ⟨?_, ?_⟩,
    (by simpa only [cpu] using returned), (by simpa only [cpu] using live),
    (by simpa only [cpu] using stack), ?_⟩
  rotate_left 2
  · exact keep_platform (by simpa only [cpu] using preserved child routes.lowReady routes.highReady)
  · have dstReg : s.readReg64 .x2 = (workSlot (layout c.cpu) i).base := go.output
    have rightReg : s.readReg64 .x1 = (operandRegion (layout c.cpu) b).base :=
      go.right (by simp [Stage.callee])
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
    simpa only [dst, left, right, dstReg, go.left, rightReg, temporaryValue, operandValue,
      readFp2, residue, Crypto.BlsFp6Mul.subtract, Crypto.BlsFp2Sub.reference,
      Crypto.BlsFpSub.reference, Crypto.BlsFpNeg.ofLE_words, Crypto.BlsFp2Add.Coefficients.values] using underlying
  · intro p outsideSpill outsideOut
    apply outside_result child routes.lowReady routes.highReady p
    · intro hit
      have dstReg : s.readReg64 .x2 = (workSlot (layout c.cpu) i).base := go.output
      exact outsideOut (by simpa only [dst, cpu, dstReg] using hit)
    · exact fun hit => outsideSpill (binary_inside c go.pointers.work p hit)

end sub

end Crypto.BlsG2Add.ARM64
