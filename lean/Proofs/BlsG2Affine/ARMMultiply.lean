import Proofs.BlsG2Affine.ARMInverse
import Proofs.BlsFp2MulStandard.ARMEqual
import Proofs.BlsFp2MulStandard.ARMTrace
import Proofs.BlsFp6Mul.ARMWordValue
import Proofs.ARM64.ImportedScheduledGuarantees

namespace Crypto.BlsG2Affine.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.AES128CTR.ARM64 (PublicRegisters RegisterFrame)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsFp6Mul (reduced product_reference)
open Crypto.BlsFp6Mul.ARM64 (packed_words packed_coefficients encoded_representation)
open Crypto.Kzg.FrMul (pack)

open Crypto.BlsFp12Mul.ARM64 (view view_mem readWords_view restore_linked_path)
open EthLib.Base.ByteOrder (ofLE)

private abbrev MultiplyInvocation := Crypto.BlsFp2MulStandard.ARM64.Invocation

def multiplyBase (base : Address) : Address := childBase base arm64MultiplyDelta

set_option maxHeartbeats 4000000 in
def multiply_invocation {base : Address} (c : Invocation base) {s : State} {offset : Nat}
    (output a b : Operand) (here : Entered base c.cpu s ⟨output, .multiply a b⟩ offset)
    (ctx : Context base c.cpu s) (readA : a.buffer ≠ .output) (readB : b.buffer ≠ .output) (writable : output.buffer ≠ .input)
    (leftApart : (⟨output, .multiply a b⟩ : Site).destination ≠ a)
    (rightApart : (⟨output, .multiply a b⟩ : Site).destination ≠ b)
    (canonA : reduced (read (layout c.cpu) s.mem a)) (canonB : reduced (read (layout c.cpu) s.mem b)) :
    MultiplyInvocation (multiplyBase base) := by
  let l := layout c.cpu
  let dest := (⟨output, .multiply a b⟩ : Site).destination
  have x0 := here.argument0 a rfl
  have x1 := here.argument1 b rfl
  have x2 := here.argument2 dest rfl
  have dstAllowed : dest.buffer ≠ .input := by
    unfold dest Site.destination
    cases output <;> simp_all [Operand.buffer]
  have dst : Crypto.BlsFp2MulStandard.ARM64.result s = dest.area l := by
    change (⟨s.readReg64 .x2, 96⟩ : Region) = _
    rw [x2]
    rfl
  have left : Crypto.BlsFp2MulStandard.ARM64.left s = a.area l := by
    change (⟨s.readReg64 .x0, 96⟩ : Region) = _
    rw [x0]
    rfl
  have right : Crypto.BlsFp2MulStandard.ARM64.right s = b.area l := by
    change (⟨s.readReg64 .x1, 96⟩ : Region) = _
    rw [x1]
    rfl
  have stack : Crypto.BlsFp2MulStandard.ARM64.stackRegion s = childFrame s 384 := rfl
  have valid := valid_layout c
  have writ p (h : (dest.area l).Contains p) : (scope base c.cpu).exclusive p :=
    writable_op c dest dstAllowed p h
  have inside p (h : (Crypto.BlsFp2MulStandard.ARM64.stackRegion s).Contains p) :
      (scope base c.cpu).exclusive p :=
    .inr (child_inside c p (child_frame_inside c here.pointers 384 (by decide) (by decide) p (stack ▸ h)))
  have separate (op : Operand) (p : Address)
      (h : (Crypto.BlsFp2MulStandard.ARM64.stackRegion s).Contains p ∧ (op.area l).Contains p) : False :=
    Operand.outsideChild valid h.2 (child_frame_inside c here.pointers 384 (by decide) (by decide) p (stack ▸ h.1))
  have pool (p : Address) (h : (mulPool base).Contains p) : constantMember base p :=
    .inr (.inr (.inl h))
  let modulusAddr := (mulPool base).base
  have aValue : Crypto.BlsFp2Mul.ARM64.values s.mem (a.address l) = read l s.mem a :=
    packed_coefficients _ _
  have bValue : Crypto.BlsFp2Mul.ARM64.values s.mem (b.address l) = read l s.mem b :=
    packed_coefficients _ _
  refine {
    cpu := s
    pc := here.pc
    running := here.live
    codeLoaded := ctx.loaded .multiply
    codeValid := c.validCode .multiply
    constantsValid := c.mulPoolValid
    squaredValid := c.validSquare
    leftValid := left.symm ▸ a.valid valid
    rightValid := right.symm ▸ b.valid valid
    resultValid := dst.symm ▸ dest.valid valid
    stackValid := stack.symm ▸ child_frame_valid c here.pointers 384 (by decide) (by decide)
    leftAlias := by rw [dst, left]; exact Operand.disjoint valid leftApart
    rightAlias := by rw [dst, right]; exact Operand.disjoint valid rightApart
    stackCode := fun p h => c.noCodeWrite p (inside p h.1) ⟨.multiply, h.2⟩
    stackConstant := fun p h => c.noConstantWrite p (inside p h.1) (pool p h.2)
    stackSquared := fun p h => c.noConstantWrite p (inside p h.1) (.inr (.inl h.2))
    stackLeft := by rw [left]; exact separate a
    stackRight := by rw [right]; exact separate b
    stackOutput := by rw [dst]; exact separate dest
    outputCode := by rw [dst]; exact fun p h => c.noCodeWrite p (writ p h.1) ⟨.multiply, h.2⟩
    outputConstants := by rw [dst]; exact fun p h => c.noConstantWrite p (writ p h.1) (pool p h.2)
    outputSquared := by rw [dst]; exact fun p h => c.noConstantWrite p (writ p h.1) (.inr (.inl h.2))
    stackAlignment := ?_
    resultAlignment := by rw [dst]; exact address_aligned c dest
    leftAlignment := by rw [left]; exact address_aligned c a
    rightAlignment := by rw [right]; exact address_aligned c b
    linkAlignment := here.linkAligned
    readLeft := by rw [left]; exact ctx.readOperand c a readA
    readRight := by rw [right]; exact ctx.readOperand c b readB
    readPool := fun p h => ctx.read p (c.readConstants p (pool p h))
    readSquare := fun p h => ctx.read p (c.readConstants p (.inr (.inl h)))
    writeOutput := by rw [dst]; exact ctx.writeOperand c dest dstAllowed
    readStack := fun p h => ctx.read p (c.readStack p (child_inside c p
      (child_frame_inside c here.pointers 384 (by decide) (by decide) p (stack ▸ h))))
    writeStack := fun p h => ctx.write p (c.writeStack p (child_inside c p
      (child_frame_inside c here.pointers 384 (by decide) (by decide) p (stack ▸ h))))
    leftLow := ?_
    leftHigh := ?_
    rightLow := ?_
    rightHigh := ?_
    modulusValue := ?_
    inverseValue := ?_
    squareValue := ?_ }
  · change (s.sp - 384#64) &&& 15#64 = 0#64
    exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq (work_aligned c here.pointers)) (by decide)
  · rw [left]; exact (congrArg (fun pair => pair.1 < Crypto.BlsFpNeg.modulus) aValue).mpr canonA.1
  · rw [left]; exact (congrArg (fun pair => pair.2 < Crypto.BlsFpNeg.modulus) aValue).mpr canonA.2
  · rw [right]; exact (congrArg (fun pair => pair.1 < Crypto.BlsFpNeg.modulus) bValue).mpr canonB.1
  · rw [right]; exact (congrArg (fun pair => pair.2 < Crypto.BlsFpNeg.modulus) bValue).mpr canonB.2
  · change pack (Crypto.BlsFp2Mul.ARM64.readWords s.mem modulusAddr 6) = _
    have v : (⟨modulusAddr, 48⟩ : Region).Valid := by
      have bound := c.mulPoolValid
      change modulusAddr.toNat + 56 ≤ 2^64 at bound
      change modulusAddr.toNat + 48 ≤ 2^64
      omega
    have same := Crypto.BlsFp2Mul.read_field_agree _ v (fun p h => ctx.constants p (pool p (by
      change modulusAddr.toNat ≤ p.toNat ∧ p.toNat < modulusAddr.toNat + 56
      change modulusAddr.toNat ≤ p.toNat ∧ p.toNat < modulusAddr.toNat + 48 at h
      exact ⟨h.1, by have := h.2; omega⟩)))
    rw [packed_words, same, c.mulPoolValue]
    decide +kernel
  · change s.mem.read64 (modulusAddr + 48#64) = _
    refine (Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ (fun i => ?_)).trans c.mulPoolInverse
    apply ctx.constants _ ∘ pool _
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.mulPoolValid _ (by
      have := i.isLt
      change 48 + i.val < 56
      omega)
  · have same := Crypto.BlsFp2Mul.ARM64.readWords_of_cells _ _ c.validSquare
      (fun p held => ctx.constants p (.inr (.inl held)))
    exact (congrArg pack same).trans c.squareValue

private theorem restored_registers {s t : State} (abi : ModeledCPUABI s t) :
    RegisterFrame Crypto.BlsFp6Mul.ARM64.keepPlatform s t := by
  refine ⟨?_, abi.vectors, abi.fpsr, abi.threadPointer⟩
  intro r accepted
  have bounds : 18 ≤ r.toNat ∧ r.toNat ≤ 29 := of_decide_eq_true accepted
  let i : Fin 13 := ⟨r.toNat - 18, by omega⟩
  have eq : BitVec.ofNat 5 (18 + i.val) = r := by
    have h : 18 + i.val = r.toNat := by dsimp [i]; omega
    rw [h]
    exact BitVec.eq_of_toNat_eq (by simp)
  have same := congrFun abi.nonvolatile i
  simpa only [nonvolatile, eq] using same

private theorem embed_multiply {base : Address} {s t : State} {events}
    (walk : LinkedExecution (Crypto.BlsFp2MulStandard.ARM64.oneImage (multiplyBase base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction walk with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op .multiply obs
      form live declared fetched ih

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem multiply_run {base : Address} (c : Invocation base) {s : State} {offset}
    (output a b : Operand) (here : Entered base c.cpu s ⟨output, .multiply a b⟩ offset)
    (ctx : Context base c.cpu s) (readA : a.buffer ≠ .output) (readB : b.buffer ≠ .output)
    (writable : output.buffer ≠ .input)
    (leftApart : (⟨output, .multiply a b⟩ : Site).destination ≠ a)
    (rightApart : (⟨output, .multiply a b⟩ : Site).destination ≠ b)
    (canonA : reduced (read (layout c.cpu) s.mem a)) (canonB : reduced (read (layout c.cpu) s.mem b)) :
    let site : Site := ⟨output, .multiply a b⟩
    let child := multiply_invocation c output a b here ctx readA readB writable leftApart rightApart canonA canonB
    let clipped := Crypto.BlsFp2MulStandard.ARM64.clipped child
    ∃ out events, ChildResult base c.cpu s out ⟨site.destination, site.operation⟩ events ∧
      Replay (imageAt base .multiply) clipped.cpu Crypto.BlsFp2MulStandard.ARM64.code events
        (runDecoded Crypto.BlsFp2MulStandard.ARM64.code clipped.cpu) := by
  intro site child clipped
  let dest := site.destination
  let mbase := multiplyBase base
  let childScope := Crypto.BlsFp2MulStandard.ARM64.scope mbase s
  have facts := Crypto.BlsFp2MulStandard.ARM64.full_serial clipped
  obtain ⟨events, walk⟩ := Crypto.BlsFp2MulStandard.ARM64.path_of_running clipped.pc clipped.codeLoaded facts.running
  have linked := Crypto.BlsFp2MulStandard.ARM64.linked walk Crypto.BlsFp2MulStandard.ARM64.allowedCode
  obtain ⟨out, actual, restored, untouched⟩ :=
    restore_linked_path linked s (show clipped.cpu = view childScope s from rfl)
  have path := embed_multiply actual
  have xa := here.argument0 a rfl
  have xb := here.argument1 b rfl
  have xd := here.argument2 dest rfl
  have frame (p : Address) (away : ¬(layout c.cpu).child.Contains p)
      (apart : ¬(dest.area (layout c.cpu)).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply untouched p
    rintro (result | stack)
    · apply apart
      change (⟨s.readReg64 .x2, 96⟩ : Region).Contains p at result
      rwa [xd] at result
    · exact away (child_frame_inside c here.pointers 384 (by decide) (by decide) p stack)
  have numeric := facts.answer
  change Crypto.BlsFp2Mul.ARM64.values _ (s.readReg64 .x2) =
    Crypto.BlsFp2MulStandard.ethlibReference
      (Crypto.BlsFp2MulStandard.ARM64.encoded (view childScope s).mem (s.readReg64 .x0))
      (Crypto.BlsFp2MulStandard.ARM64.encoded (view childScope s).mem (s.readReg64 .x1)) at numeric
  rw [restored] at numeric
  simp only [Crypto.BlsFp2Mul.ARM64.values, Crypto.BlsFp2MulStandard.ARM64.encoded,
    Crypto.BlsFp2MulStandard.ARM64.encodeCoefficient, view_mem, readWords_view, xa, xb, xd] at numeric
  have term (p : Address) : Crypto.BlsFp2MulStandard.ARM64.encoded s.mem p =
      Crypto.BlsFp2Mul.ARM64.encoded s.mem p := rfl
  change Crypto.BlsFp2Mul.ARM64.values out.mem (dest.address (layout c.cpu)) =
    Crypto.BlsFp2MulStandard.ethlibReference
      (Crypto.BlsFp2MulStandard.ARM64.encoded s.mem (a.address (layout c.cpu)))
      (Crypto.BlsFp2MulStandard.ARM64.encoded s.mem (b.address (layout c.cpu))) at numeric
  rw [Crypto.BlsFp2MulStandard.ethlib_agreement _ _
    (by
      simp only [Crypto.BlsFp2MulStandard.ARM64.encoded, Crypto.BlsFp2MulStandard.ARM64.decode_coefficient]
      have h := child.leftLow
      change pack (Crypto.BlsFp2Mul.ARM64.readWords s.mem (s.readReg64 .x0) 6) < _ at h
      rwa [xa] at h)
    (by
      simp only [Crypto.BlsFp2MulStandard.ARM64.encoded, Crypto.BlsFp2MulStandard.ARM64.decode_coefficient]
      have h := child.leftHigh
      change pack (Crypto.BlsFp2Mul.ARM64.readWords s.mem (s.readReg64 .x0 + 48#64) 6) < _ at h
      rwa [xa] at h)
    (by
      simp only [Crypto.BlsFp2MulStandard.ARM64.encoded, Crypto.BlsFp2MulStandard.ARM64.decode_coefficient]
      have h := child.rightLow
      change pack (Crypto.BlsFp2Mul.ARM64.readWords s.mem (s.readReg64 .x1) 6) < _ at h
      rwa [xb] at h)
    (by
      simp only [Crypto.BlsFp2MulStandard.ARM64.encoded, Crypto.BlsFp2MulStandard.ARM64.decode_coefficient]
      have h := child.rightHigh
      change pack (Crypto.BlsFp2Mul.ARM64.readWords s.mem (s.readReg64 .x1 + 48#64) 6) < _ at h
      rwa [xb] at h),
    packed_coefficients, ← product_reference, term, term, encoded_representation, encoded_representation] at numeric
  have returns := facts.returns
  have running := facts.running
  have before : CPUProjection clipped.cpu = CPUProjection s := rfl
  have after : CPUProjection (runDecoded Crypto.BlsFp2MulStandard.ARM64.code clipped.cpu) =
      CPUProjection out := by rw [restored]; rfl
  rw [restored] at returns running
  have abi := modeled_abi_of_projection s clipped.cpu _ out before after facts.abi
  refine ⟨out, events, ⟨path, ⟨numeric, ?_, ?_⟩, frame, returns, running, abi.stack,
    restored_registers abi⟩, walk⟩
  · rw [show (⟨site.destination, site.operation⟩ : Site).destination = dest from site.destination_idempotent]
    exact numeric
  · intro op other _
    exact read_kept (valid_layout c) other.symm frame

end Crypto.BlsG2Affine.ARM64
