import Proofs.BlsG2Affine.X86Short
import Proofs.BlsFp2MulStandard.X86Equal

namespace Crypto.BlsG2Affine.X86_64

variable [FeatureProfile]
open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private theorem multiply_resume_fits (fast : Bool) (site : Crypto.BlsFp2MulStandard.Site) :
    site.x86Offset + 5 <
      Crypto.Keccak256.byteLength (Crypto.BlsFp2MulStandard.X86_64.imageBytes fast .wrapper) := by
  cases fast <;> cases site <;> decide +kernel

private theorem multiply_callee_fits (fast : Bool) (site : Crypto.BlsFp2MulStandard.Site) :
    0 < Crypto.Keccak256.byteLength (Crypto.BlsFp2MulStandard.X86_64.imageBytes fast
      (Crypto.BlsFp2MulStandard.X86_64.operationImage fast site.op)) := by
  cases fast <;> cases site <;> decide +kernel

def multiply_resources {base : Val} (c : Invocation base) {s : Cpu} (ctx : Context c.cpu s)
    (output a b : Operand) {off : Nat}
    (entry : Entered c.cpu s ⟨output, .multiply a b⟩ off)
    (member : (⟨output, .multiply a b⟩, off) ∈ stages)
    (dstAllowed : (⟨output, .multiply a b⟩ : Site).destination.buffer ≠ .input)
    (readA : a.buffer ≠ .output)
    (apartA : (⟨output, .multiply a b⟩ : Site).destination ≠ a)
    (canonA : reduced (read (layout c.cpu) s.mem a))
    (readB : b.buffer ≠ .output) (apartB : (⟨output, .multiply a b⟩ : Site).destination ≠ b)
    (canonB : reduced (read (layout c.cpu) s.mem b)) :
    Crypto.BlsFp2MulStandard.X86_64.Resources accelerated (anchor c.cpu x86MultiplyDelta).rip := by
  let dest := (⟨output, .multiply a b⟩ : Site).destination
  let l := layout c.cpu
  have dst : Crypto.BlsFp2MulStandard.X86_64.outputRegion s = dest.area l := by
    simp only [Crypto.BlsFp2MulStandard.X86_64.outputRegion, entry.arg2 dest rfl]
    rfl
  have leftAddr : Crypto.BlsFp2MulStandard.X86_64.leftRegion s = a.area l := by
    simp only [Crypto.BlsFp2MulStandard.X86_64.leftRegion, entry.arg0 a rfl]
    rfl
  have rightAddr : Crypto.BlsFp2MulStandard.X86_64.rightRegion s = b.area l := by
    simp only [Crypto.BlsFp2MulStandard.X86_64.rightRegion, entry.arg1 b rfl]
    rfl
  have stack : Crypto.BlsFp2MulStandard.X86_64.stackRegion s = childFrame c.cpu 312 := child_frame_at entry (by decide)
  have link : Crypto.BlsFp2MulStandard.X86_64.linkRegion s = regionSlice (frame c.cpu) 1160 8 := link_slice entry
  have childStack (p : Val) (held : (Crypto.BlsFp2MulStandard.X86_64.stackRegion s).Contains p) :
      (layout c.cpu).child.Contains p := child_frame_inside c (by decide) p (stack ▸ held)
  have underStack (p : Val) (held : (Crypto.BlsFp2MulStandard.X86_64.stackRegion s).Contains p) :=
    child_inside c p (childStack p held)
  have underLink (p : Val) (held : (Crypto.BlsFp2MulStandard.X86_64.linkRegion s).Contains p) :=
    child_inside c p (link_inside (c := c) entry p held)
  have underDest (p : Val) (held : (Crypto.BlsFp2MulStandard.X86_64.outputRegion s).Contains p) :=
    output_exclusive c dest dstAllowed p (dst ▸ held)
  have code (image : Crypto.BlsFp2MulStandard.X86_64.ImageId) :
      Crypto.BlsFp2MulStandard.X86_64.imageAddress accelerated s.rip image = (Image.multiply image).address c.cpu := by
    rw [entry.pc]
    rfl
  have extent (image : Crypto.BlsFp2MulStandard.X86_64.ImageId) :
      Crypto.BlsFp2MulStandard.X86_64.imageRegion accelerated s image = (Image.multiply image).region c.cpu := by
    rw [Crypto.BlsFp2MulStandard.X86_64.imageRegion, code]
    rfl
  have pool (op) : Crypto.BlsFp2MulStandard.X86_64.poolRegion accelerated s op = multiplyPool c.cpu op := by
    have follows : s.rip = (anchor c.cpu x86MultiplyDelta).rip := entry.pc
    cases op <;> simp only [Crypto.BlsFp2MulStandard.X86_64.poolRegion, multiplyPool, follows]
  have allowsPool (op) (p : Val) (held : (Crypto.BlsFp2MulStandard.X86_64.poolRegion accelerated s op).Contains p) :
      constants c.cpu p := .inr (.inl ⟨op, pool op ▸ held⟩)
  have lengths (fast : Bool) (q : Cpu) (op) :
      48 ≤ (Crypto.BlsFp2MulStandard.X86_64.poolRegion fast q op).bytes := by
    cases fast <;> cases op <;> first | exact Nat.le_refl 48 | exact (by decide : 48 ≤ 56)
  have mulLength (fast : Bool) (q : Cpu) :
      (Crypto.BlsFp2MulStandard.X86_64.poolRegion fast q .multiply).bytes = 56 := by cases fast <;> rfl
  have leftCan : (Crypto.BlsFp2MulStandard.X86_64.readCoefficients s.mem (Crypto.BlsFp2MulStandard.X86_64.leftRegion s).base).canonical := by
    rw [leftAddr]
    change (BlsFpNeg.ARM64.readWords (byteView s.mem) (a.address l)).value < _ ∧
      (BlsFpNeg.ARM64.readWords (byteView s.mem) (a.address l + 48#64)).value < _
    rw [← limbs_view, ← limbs_view]
    exact canonA
  have rightCan : (Crypto.BlsFp2MulStandard.X86_64.readCoefficients s.mem (Crypto.BlsFp2MulStandard.X86_64.rightRegion s).base).canonical := by
    rw [rightAddr]
    change (BlsFpNeg.ARM64.readWords (byteView s.mem) (b.address l)).value < _ ∧
      (BlsFpNeg.ARM64.readWords (byteView s.mem) (b.address l + 48#64)).value < _
    rw [← limbs_view, ← limbs_view]
    exact canonB
  refine {
    cpu := s
    authority := c.authority
    pc := entry.pc
    live := entry.live
    loaded := fun image => (code image).symm ▸ ctx.mapped (.multiply image)
    executeCode := fun image => (code image).symm ▸ (c.codeRights (.multiply image)).code
    codeValid := fun image => (extent image).symm ▸ c.codeValid (.multiply image)
    leftValid := leftAddr.symm ▸ a.valid (valid_layout c)
    rightValid := rightAddr.symm ▸ b.valid (valid_layout c)
    outputValid := dst.symm ▸ dest.valid (valid_layout c)
    stackValid := stack.symm ▸ child_frame_valid c (by decide)
    linkValid := link.symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by change 1160 + 8 ≤ 1512; decide)
    poolValid := fun op => (pool op).symm ▸ c.multiplyPoolValid op
    stackCode := fun im p both => c.separated p (.inr (underStack p both.1)) (.inl ⟨.multiply im, extent im ▸ both.2⟩)
    outputCode := fun im p both => c.separated p (underDest p both.1) (.inl ⟨.multiply im, extent im ▸ both.2⟩)
    stackLeft := fun p both => a.outsideChild (valid_layout c) (leftAddr ▸ both.2) (childStack p both.1)
    stackRight := fun p both => b.outsideChild (valid_layout c) (rightAddr ▸ both.2) (childStack p both.1)
    stackOutput := fun p both => dest.outsideChild (valid_layout c) (dst ▸ both.2) (childStack p both.1)
    stackLink := stack.symm ▸ child_frame_separate c entry (by decide)
    stackPool := fun op p both => c.separated p (.inr (underStack p both.1)) (.inr (.inl (allowsPool op p both.2)))
    outputLink := fun p both => dest.outsideChild (valid_layout c) (dst ▸ both.1) (link_inside (c := c) entry p both.2)
    outputPool := fun op p both => c.separated p (underDest p both.1) (.inr (.inl (allowsPool op p both.2)))
    outputLeft := dst.symm ▸ leftAddr.symm ▸ Operand.disjoint (valid_layout c) apartA
    outputRight := dst.symm ▸ rightAddr.symm ▸ Operand.disjoint (valid_layout c) apartB
    readLeft := leftAddr.symm ▸ read_operand c a readA
    readRight := rightAddr.symm ▸ read_operand c b readB
    readStack := fun p held => c.readStack p (underStack p held)
    writeStack := fun p held => c.writeStack p (underStack p held)
    readPool := fun op p held => c.readConstants p (allowsPool op p held)
    readLink := fun p held => c.readStack p (underLink p held)
    writeOutput := dst.symm ▸ write_operand c dest dstAllowed
    leftCanonical := leftCan
    rightCanonical := rightCan
    leftAligned := leftAddr.symm ▸ operand_aligned c a
    rightAligned := rightAddr.symm ▸ operand_aligned c b
    outputAligned := dst.symm ▸ operand_aligned c dest
    stackAligned := nested_stack_aligned c entry
    returnCanonical := continuation_canonical c entry member
    localCanonical := ?_
    calleeCanonical := ?_
    modulusValue := ?_
    inverseValue := ?_ }
  
  · intro site
    change canonical (s.rip + BitVec.ofNat 64 (site.x86Offset + 5)) = true
    have canon := ((c.codeRights (.multiply .wrapper)).code (site.x86Offset + 5)
      (multiply_resume_fits accelerated site)).1
    rw [← code .wrapper] at canon
    exact canon
  · intro site
    rw [Crypto.BlsFp2MulStandard.X86_64.callee_image]
    rw [code]
    have can := ((c.codeRights (.multiply (Crypto.BlsFp2MulStandard.X86_64.operationImage accelerated site.op))).code
      0 (multiply_callee_fits accelerated site)).1
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using can
  · intro op
    rw [pool, ← limbs_view, ← c.multiplyModulus op]
    apply read_constants c ctx _ (c.multiplyPoolValid op)
      (pool op ▸ lengths accelerated s op)
    intro p held
    apply allowsPool op p
    rw [pool op]
    exact ⟨held.1, Nat.lt_of_lt_of_le held.2 (Nat.add_le_add_left (pool op ▸ lengths accelerated s op) _)⟩
  · rw [pool, ← c.multiplyInverse, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply ctx.constants
    apply allowsPool .multiply
    rw [pool]
    apply caller_region_contains_offset _ (c.multiplyPoolValid .multiply)
    rw [← pool .multiply, mulLength]
    omega

theorem multiply_execution {base : Val} (c : Invocation base) {s : Cpu} (ctx : Context c.cpu s)
    (output a b : Operand) {off : Nat}
    (entry : Entered c.cpu s ⟨output, .multiply a b⟩ off)
    (member : (⟨output, .multiply a b⟩, off) ∈ stages)
    (dstAllowed : (⟨output, .multiply a b⟩ : Site).destination.buffer ≠ .input)
    
    (readA : a.buffer ≠ .output)
    (apartA : (⟨output, .multiply a b⟩ : Site).destination ≠ a)
    (canonA : reduced (read (layout c.cpu) s.mem a))
    (readB : b.buffer ≠ .output) (apartB : (⟨output, .multiply a b⟩ : Site).destination ≠ b)
    (canonB : reduced (read (layout c.cpu) s.mem b)) :
    let resources := multiply_resources c ctx output a b entry member dstAllowed readA apartA canonA readB apartB canonB
    ∃ events, ShortResult c s (Crypto.BlsFp2MulStandard.X86_64.complete accelerated s)
        ⟨output, .multiply a b⟩ events ∧
      Crypto.BlsFp2MulStandard.X86_64.CallObservation accelerated s (Crypto.BlsFp2MulStandard.X86_64.clipped resources).authority events := by
  let resources := multiply_resources c ctx output a b entry member dstAllowed readA apartA canonA readB apartB canonB
  let inner := Crypto.BlsFp2MulStandard.X86_64.clipped resources
  let site : Site := ⟨output, .multiply a b⟩
  let dest := site.destination
  let out := Crypto.BlsFp2MulStandard.X86_64.complete accelerated s
  obtain ⟨events, walk, result, observed⟩ := Crypto.BlsFp2MulStandard.X86_64.full_execution inner
  have widened := Crypto.BlsFp2MulStandard.X86_64.widen_serial (Crypto.BlsFp2MulStandard.X86_64.clipped_subset resources) walk
  have outer : Path c.cpu c.authority s events out := by
    simpa only [List.append_nil] using Path.multiply entry.pc widened (.nil _)
  have stack : Crypto.BlsFp2MulStandard.X86_64.stackRegion s = childFrame c.cpu 312 := child_frame_at entry (by decide)
  have dst := entry.arg2 dest rfl
  have xa := entry.arg0 a rfl
  have xb := entry.arg1 b rfl
  have unchanged (p : Val) (awayChild : ¬(layout c.cpu).child.Contains p)
      (awayDest : ¬(dest.area (layout c.cpu)).Contains p) :
      (byteView out.mem).cells p = (byteView s.mem).cells p := by
    apply cells_agree
    apply walk.keeps_unwritable p
    intro grant
    rcases inner.scopeAuthority.write p grant with written | frame
    · change (⟨s.regs.get .rdx, 96⟩ : Region).Contains p at written
      rw [dst] at written
      exact awayDest written
    · exact awayChild (child_frame_inside c (by decide) p (stack ▸ frame))
  have after := ctx.advance (c := c) (fun p offScope => unchanged p
    (fun sub => offScope (.inr (child_inside c p sub)))
    (fun sub => offScope (output_exclusive c dest dstAllowed p sub)))
  refine ⟨events, ⟨outer, after, ?_, unchanged, result.returns, result.stack, result.saved, result.live⟩, observed⟩
  let operandA := BlsFp2Mul.coeffs (byteView s.mem) (a.address (layout c.cpu))
  let operandB := BlsFp2Mul.coeffs (byteView s.mem) (b.address (layout c.cpu))
  have canonicalA : operandA.canonical := by
    change reduced operandA.values
    rw [read_coefficients]
    exact canonA
  have canonicalB : operandB.canonical := by
    change reduced operandB.values
    rw [read_coefficients]
    exact canonB
  have arithmetic := result.value
  change (BlsFp2Mul.coeffs (byteView out.mem) (s.regs.get .rdx)).values =
    Crypto.BlsFp2MulStandard.ethlibReference
      (BlsFp2Mul.coeffs (byteView s.mem) (s.regs.get .rdi)).bytes
      (BlsFp2Mul.coeffs (byteView s.mem) (s.regs.get .rsi)).bytes at arithmetic
  rw [dst, xa, xb, read_coefficients] at arithmetic
  change read (layout c.cpu) out.mem dest =
    Crypto.BlsFp2MulStandard.ethlibReference operandA.bytes operandB.bytes at arithmetic
  rw [Crypto.BlsFp2MulStandard.ethlib_agreement _ _ (by simpa only [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words] using canonicalA.1) (by simpa only [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words] using canonicalA.2) (by simpa only [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words] using canonicalB.1) (by simpa only [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words] using canonicalB.2),
    ← BlsFp6Mul.product_reference, coefficients_bytes, coefficients_bytes] at arithmetic
  simpa only [operandA, operandB, read_coefficients] using arithmetic

end Crypto.BlsG2Affine.X86_64

