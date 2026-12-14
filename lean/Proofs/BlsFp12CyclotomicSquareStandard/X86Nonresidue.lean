import Proofs.BlsFp12CyclotomicSquareStandard.X86ChildBounds
import Proofs.BlsFp12CyclotomicSquareStandard.X86ChildResult
import Proofs.BlsFp2MulNrStandard.X86Equal

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

namespace Crypto.BlsFp12CyclotomicSquareStandard.X86_64.Nonresidue

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.X86_64 (byteView byteView_read64 Event savedReg)
open Crypto.BlsFp6Mul (reduced nonresidue)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (disclosure_region_offset)
open Crypto.BlsFp2MulNrStandard.X86_64
  (Call Run childBase wrapperRegion scalarRegion pool left right dst frame outerLink native
    lane coefficientValues resultWords build_run events)
open Crypto.Keccak256 (byteLength)

abbrev entry (origin : Cpu) := (anchor origin (if hasADX then x86ShaNonresidueDelta else x86NonresidueDelta)).rip

private def scalar (hi : Bool) : Crypto.BlsFp2MulNrStandard.X86_64.ImageId :=
  if hi then .add else .sub

private def kind (hi : Bool) : Crypto.BlsFp2MulStandard.Operation :=
  if hi then .add else .subtract

private theorem pool_link (origin : Cpu) (hi : Bool) :
    pool hasADX (entry origin) hi = arithmeticPool origin (kind hi) := by
  cases hi
  · change (⟨childBase hasADX (entry origin) false +
      BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.x86ModulusOffset, 48⟩ : Region) =
      arithmeticPool origin .subtract
    cases ‹FeatureProfile› with
    | mk fast => cases fast <;>
      simp only [entry, anchor, arithmeticPool, Crypto.BlsFp2MulStandard.X86_64.poolRegion,
        Crypto.BlsFp2MulStandard.X86_64.imageAddress, Crypto.BlsFp2MulStandard.X86_64.callee,
        childBase, hasADX, Bool.false_eq_true, if_true, if_false, BitVec.add_assoc] <;> rfl
  · change (⟨childBase hasADX (entry origin) true +
      BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.x86ModulusOffset, 48⟩ : Region) =
      arithmeticPool origin .add
    cases ‹FeatureProfile› with
    | mk fast => cases fast <;>
      simp only [entry, anchor, arithmeticPool, Crypto.BlsFp2MulStandard.X86_64.poolRegion,
        Crypto.BlsFp2MulStandard.X86_64.imageAddress, Crypto.BlsFp2MulStandard.X86_64.callee,
        childBase, hasADX, Bool.false_eq_true, if_true, if_false, BitVec.add_assoc] <;> rfl

private theorem words_eq (s : Cpu) (b : Val) : memoryWords s b = readWords (byteView s.mem) b := by
  simp only [memoryWords, readWords, byteView_read64]

private theorem spans {base : Val} (c : Invocation base) (image : Image) :
    Read (image.region c.cpu) {c.authority with readable := c.authority.executable} := by
  intro p hit
  obtain ⟨i, addr⟩ := disclosure_region_offset _ _ hit
  rw [addr]
  exact (c.codeRights image).code i.val i.isLt

def invocation {base : Val} (c : Invocation base) {s : Cpu} {off : Nat}
    (ctx : Context c.cpu s) (i : Fin 11) (a : Operand)
    (go : Entered c.cpu s ⟨i, .nonresidue a⟩ off)
    (member : (⟨i, .nonresidue a⟩, off) ∈ stages) (fresh : Operand.work i ≠ a)
    (aCan : reduced (read (layout c.cpu) s.mem a)) : Call hasADX (entry c.cpu) := by
  have d : dst s = (Operand.work i).region (layout c.cpu) := by
    unfold dst; rw [go.arg1 (.work i) rfl]; rfl
  have l : left s = a.region (layout c.cpu) := by unfold left; rw [go.arg0 a rfl]; rfl
  have f : Crypto.BlsFp2MulNrStandard.X86_64.frame s = childFrame c.cpu 32 := child_frame_at go (by decide)
  have q : outerLink s = regionSlice (X86_64.frame c.cpu) 1160 8 := link_slice go
  have valid := valid_layout c
  have wrap : wrapperRegion (entry c.cpu) = (Image.nonresidue .wrapper).region c.cpu := by
    unfold Image.region Image.address
    unfold entry
    unfold wrapperRegion
    congr 1
    exact (Crypto.BlsFp2MulNrStandard.X86_64.wrapper_code_size hasADX).symm
  have inner (hi : Bool) : scalarRegion hasADX (entry c.cpu) hi =
      (Image.nonresidue (scalar hi)).region c.cpu := by cases hi <;> rfl
  have onFrame (p : Val) (h : (Crypto.BlsFp2MulNrStandard.X86_64.frame s).Contains p) : (layout c.cpu).child.Contains p :=
    child_frame_inside c (by decide) p (f ▸ h)
  have onDest (p : Val) (h : (dst s).Contains p) : (scope c.cpu).exclusive p :=
    output_exclusive c i p (d ▸ h)
  have onLink (p : Val) (h : (outerLink s).Contains p) : (layout c.cpu).child.Contains p :=
    link_inside (c := c) go p h
  have safe : 32 ≤ (s.regs.get .rsp).toNat := by
    have space := c.stackAvailable
    change 1704 ≤ _ at space
    rw [go.sp]
    change 32 ≤ (c.cpu.regs.get .rsp - 536#64 - 8#64).toNat
    rw [BitVec.sub_sub]
    change 32 ≤ (c.cpu.regs.get .rsp - 544#64).toNat
    have endAddr := Crypto.HMACSHA256.frame_base_end (c.cpu.regs.get .rsp) 544 (by omega)
    omega
  rw [← read_value] at aCan
  refine {
    cpu := s
    authority := c.authority
    pc := go.pc
    live := go.live
    wrapperLoaded := by simpa only [Image.bytes, Image.address, entry,
      Crypto.BlsFp2MulNrStandard.X86_64.imageBytes, Crypto.BlsFp2MulNrStandard.X86_64.imageAddress]
      using (ctx.mapped (.nonresidue .wrapper))
    scalarLoaded := by
      intro hi
      cases hi
      · exact ctx.mapped (.nonresidue .sub)
      · exact ctx.mapped (.nonresidue .add)
    wrapperExtent := wrap.symm ▸ c.codeValid (.nonresidue .wrapper)
    scalarExtent := fun hi => (inner hi).symm ▸ c.codeValid (.nonresidue (scalar hi))
    poolExtent := fun hi => (pool_link c.cpu hi).symm ▸ c.arithmeticValid (kind hi)
    stackExtent := f.symm ▸ child_frame_valid c (by decide)
    leftExtent := l.symm ▸ a.valid valid
    dstExtent := d.symm ▸ (Operand.work i).valid valid
    linkExtent := q.symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by change 1160 + 8 ≤ 1704; decide)
    stackNoWrap := safe
    alignedSP := nested_stack_aligned c go
    alignedLeft := l.symm ▸ operand_aligned c a
    alignedOut := d.symm ▸ operand_aligned c (Operand.work i)
    canonicalReturn := continuation_canonical c go member
    outputLeft := by rw [d, l]; exact Operand.disjoint valid fresh
    outputWrapper := fun p h => c.separated p (onDest p h.1) (.inl ⟨.nonresidue .wrapper, wrap ▸ h.2⟩)
    outputScalar := fun hi p h => c.separated p (onDest p h.1) (.inl ⟨.nonresidue (scalar hi), inner hi ▸ h.2⟩)
    outputPool := fun hi p h => c.separated p (onDest p h.1) (.inr (.inl ⟨kind hi, pool_link c.cpu hi ▸ h.2⟩))
    outputLink := fun p h => (Operand.work i).outsideChild valid (d ▸ h.1) (onLink p h.2)
    stackLeft := fun p h => a.outsideChild valid (l ▸ h.2) (onFrame p h.1)
    stackDst := fun p h => (Operand.work i).outsideChild valid (d ▸ h.2) (onFrame p h.1)
    stackWrapper := fun p h => c.separated p (.inr (child_inside c p (onFrame p h.1))) (.inl ⟨.nonresidue .wrapper, wrap ▸ h.2⟩)
    stackScalar := fun hi p h => c.separated p (.inr (child_inside c p (onFrame p h.1))) (.inl ⟨.nonresidue (scalar hi), inner hi ▸ h.2⟩)
    stackPool := fun hi p h => c.separated p (.inr (child_inside c p (onFrame p h.1))) (.inr (.inl ⟨kind hi, pool_link c.cpu hi ▸ h.2⟩))
    stackLink := fun p h => child_frame_separate c go (n := 32) (by decide) p ⟨f ▸ h.1, h.2⟩
    execWrapper := fun p h => spans c (.nonresidue .wrapper) p (wrap ▸ h)
    execScalar := fun hi p h => spans c (.nonresidue (scalar hi)) p (inner hi ▸ h)
    readLeft := l.symm ▸ read_operand c a
    readPool := fun hi => (pool_link c.cpu hi).symm ▸ arithmetic_read c (kind hi)
    readFrame := fun p h => c.readStack p (child_inside c p (onFrame p h))
    readLink := fun p h => c.readStack p (child_inside c p (onLink p h))
    readOut := fun p h => read_operand c (.work i) p (d ▸
      Crypto.BlsFp2MulNrStandard.X86_64.lane_member rfl (d.symm ▸ (Operand.work i).valid valid) h)
    writeFrame := fun p h => c.writeStack p (child_inside c p (onFrame p h))
    writeOut := d.symm ▸ write_operand c i
    modulusMatches := fun hi => by rw [words_eq, pool_link]; exact arithmetic_match c ctx (kind hi)
    canonicalLeft := ?_
  }
  · intro hi
    rw [words_eq, l]
    cases hi
    · change (readWords (byteView s.mem) ((a.region (layout c.cpu)).base + 0#64)).value < _
      rw [BitVec.add_zero]
      exact aCan.1
    · exact aCan.2

theorem execute {base : Val} (c : Invocation base) {s : Cpu} {off : Nat}
    (ctx : Context c.cpu s) (i : Fin 11) (a : Operand)
    (go : Entered c.cpu s ⟨i, .nonresidue a⟩ off)
    (member : (⟨i, .nonresidue a⟩, off) ∈ stages) (fresh : Operand.work i ≠ a)
    (aCan : reduced (read (layout c.cpu) s.mem a)) :
    let child := invocation c ctx i a go member fresh aCan
    let out := native hasADX (entry c.cpu) s
    ∃ head low middle high tail, Run child head low middle high tail ∧
      ChildResult c s out ⟨i, .nonresidue a⟩ (events child head low middle high tail) := by
  let child := invocation c ctx i a go member fresh aCan
  let out := native hasADX (entry c.cpu) s
  have cpu : child.cpu = s := rfl
  have auth : child.authority = c.authority := rfl
  obtain ⟨head, low, middle, high, tail, run⟩ := build_run child
  have serial := run.serial
  have verified := run.verified_result out.mem (by simp only [cpu]; exact fun _ _ => rfl)
  have pc : (entry c.cpu) = (anchor c.cpu (if hasADX then x86ShaNonresidueDelta else x86NonresidueDelta)).rip := rfl
  have route : Path c.cpu c.authority s (events child head low middle high tail) out := by
    have replay := serial.1
    rw [cpu, auth] at replay
    have step := Path.nonresidue (child := {s with rip := entry c.cpu}) pc replay (.nil _)
    simpa only [List.append_nil] using step
  have d : dst s = (Operand.work i).region (layout c.cpu) := by
    unfold dst; rw [go.arg1 (.work i) rfl]; rfl
  have l : left s = a.region (layout c.cpu) := by unfold left; rw [go.arg0 a rfl]; rfl
  have f : Crypto.BlsFp2MulNrStandard.X86_64.frame s = childFrame c.cpu 32 := child_frame_at go (by decide)
  have outside (p : Val) (awayChild : ¬(layout c.cpu).child.Contains p)
      (away : ¬((Operand.work i).region (layout c.cpu)).Contains p) :
      (byteView out.mem).cells p = (byteView s.mem).cells p := by
    have same := serial.2 p (by
      change ¬((Crypto.BlsFp2MulNrStandard.X86_64.frame child.cpu).Contains p ∨ (dst child.cpu).Contains p)
      rw [cpu, f, d]
      exact fun hit => hit.elim (fun h => awayChild (child_frame_inside c (by decide) p h)) away)
    rw [cpu] at same
    exact congrArg (fun value => some (none, value)) same
  have after : Context c.cpu out := ctx.advance (c := c) (fun p offScope => outside p
    (fun stack => offScope (.inr (child_inside c p stack)))
    (fun writes => offScope (output_exclusive c i p writes)))
  refine ⟨head, low, middle, high, tail, run, route, after, ⟨?_, ?_⟩, outside,
    verified.returns, verified.stack, verified.saved, verified.live⟩
  · rw [← read_value] at aCan
    have values := verified.value
    rw [cpu, d, l] at values
    have e (out : Cpu) (region : Region) :
        coefficientValues out region = (Crypto.BlsFp6Neg.readFp2 (byteView out.mem) region.base).values := by
      unfold coefficientValues
      simp only [words_eq, lane, Crypto.HMACSHA256.regionSlice,
        Crypto.BlsFp2MulNrStandard.X86_64.offset, if_pos rfl, Bool.false_eq_true, if_false]
      simp [Crypto.BlsFp6Neg.readFp2, Crypto.BlsFp2Add.Coefficients.values]
    have words (region : Region) :
        resultWords s region = (Crypto.BlsFp6Neg.readFp2 (byteView s.mem) region.base).bytes := by
      unfold resultWords
      simp only [words_eq, lane, Crypto.HMACSHA256.regionSlice,
        Crypto.BlsFp2MulNrStandard.X86_64.offset, if_pos rfl, Bool.false_eq_true, if_false]
      simp [Crypto.BlsFp6Neg.readFp2, Crypto.BlsFp2Add.Coefficients.bytes]
    rw [e, words] at values
    rw [Crypto.BlsFp2MulNrStandard.ethlib_agreement _
      (by rw [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words]; exact aCan.1)
      (by rw [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words]; exact aCan.2)] at values
    simp only [Operation.concrete, ← read_value]
    simp only [Crypto.BlsFp2MulNr.reference, Crypto.BlsFpSub.reference, Crypto.BlsFpAdd.reference,
      Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] at values
    exact values
  · intro arg apart
    exact preserved_read (valid_layout c) apart.symm outside

end Crypto.BlsFp12CyclotomicSquareStandard.X86_64.Nonresidue
