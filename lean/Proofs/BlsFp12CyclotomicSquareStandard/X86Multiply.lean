import Proofs.BlsFp12CyclotomicSquareStandard.X86ChildBounds
import Proofs.BlsFp12CyclotomicSquareStandard.X86ChildResult
import Proofs.BlsFp2MulStandard.X86Equal

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace Crypto.BlsFp12CyclotomicSquareStandard.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.X86_64 (byteView Event savedReg)
open Crypto.BlsFp6Mul (reduced product_reference)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice slice_inside)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFp2MulStandard.X86_64
  (ImageId imageAddress imageBytes resume callee complete clipped clipped_subset
    full_execution CallObservation readCoefficients)

private theorem multiply_pool {start s : Cpu}
    (pc : s.rip = (anchor start (if hasADX then x86ShaMulDelta else x86MulDelta)).rip) (op : BlsFp2MulStandard.Operation) :
    Crypto.BlsFp2MulStandard.X86_64.poolRegion hasADX s op = arithmeticPool start op := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> cases op <;>
    simp only [Crypto.BlsFp2MulStandard.X86_64.poolRegion, pc, arithmeticPool, imageAddress, anchor,
      Crypto.BlsFp2MulStandard.X86_64.imageAddress, Crypto.BlsFp2MulStandard.X86_64.poolRegion,
      Crypto.BlsFpMul.X86_64.StandardCall.poolRegion, Crypto.BlsFpMul.X86_64.ADX.poolRegion,
      hasADX, if_true, if_false, Bool.false_eq_true, BitVec.add_assoc] <;> rfl

def multiply_resources {base : Val} (c : Invocation base) {s : Cpu} {off : Nat}
    (ctx : Context c.cpu s) (i : Fin 11) (a b : Operand)
    (go : Entered c.cpu s ⟨i, .multiply a b⟩ off)
    (member : (⟨i, .multiply a b⟩, off) ∈ stages) (fresh : Operand.work i ≠ a ∧ Operand.work i ≠ b)
    (aCan : reduced (read (layout c.cpu) s.mem a))
    (bCan : reduced (read (layout c.cpu) s.mem b)) :
    Crypto.BlsFp2MulStandard.X86_64.Resources hasADX (anchor c.cpu (if hasADX then x86ShaMulDelta else x86MulDelta)).rip := by
  have pc : s.rip = (anchor c.cpu (if hasADX then x86ShaMulDelta else x86MulDelta)).rip := go.pc
  have d : Crypto.BlsFp2MulStandard.X86_64.outputRegion s = (Operand.work i).region (layout c.cpu) := by
    change (⟨s.regs.get .rdx, 96⟩ : Region) = _
    rw [go.arg2 (Operand.work i) rfl]
    rfl
  have l : Crypto.BlsFp2MulStandard.X86_64.leftRegion s = a.region (layout c.cpu) := by
    change (⟨s.regs.get .rdi, 96⟩ : Region) = _
    rw [go.arg0 a rfl]
    rfl
  have r : Crypto.BlsFp2MulStandard.X86_64.rightRegion s = b.region (layout c.cpu) := by
    change (⟨s.regs.get .rsi, 96⟩ : Region) = _
    rw [go.arg1 b rfl]
    rfl
  have f : Crypto.BlsFp2MulStandard.X86_64.stackRegion s = childFrame c.cpu 312 := child_frame_at go (by decide)
  have link : Crypto.BlsFp2MulStandard.X86_64.linkRegion s = regionSlice (frame c.cpu) 1160 8 := link_slice go
  have pool := multiply_pool pc
  have img (id : ImageId) : Crypto.BlsFp2MulStandard.X86_64.imageRegion hasADX s id =
      (Image.multiply id).region c.cpu := by
    simp only [Crypto.BlsFp2MulStandard.X86_64.imageRegion, Image.region, Image.address, Image.bytes, pc]
  have addrAt (id : ImageId) : imageAddress hasADX s.rip id = (Image.multiply id).address c.cpu :=
    congrArg Region.base (img id)
  have spill (p : Val) (held : (childFrame c.cpu 312).Contains p) : (layout c.cpu).child.Contains p :=
    child_frame_inside c (by decide) p held
  have allStack (p : Val) (held : (childFrame c.cpu 312).Contains p) : (frame c.cpu).Contains p :=
    child_inside c p (spill p held)
  have outputStack := output_exclusive c i
  have valid := valid_layout c
  have executable (id : ImageId) (j : Nat) (fit : j < byteLength (imageBytes hasADX id)) :
      canonical (imageAddress hasADX s.rip id + BitVec.ofNat 64 j) = true ∧
        c.authority.executable (imageAddress hasADX s.rip id + BitVec.ofNat 64 j) :=
    (addrAt id).symm ▸ (c.codeRights (.multiply id)).code j fit
  refine {
    cpu := s
    authority := c.authority
    pc := pc
    live := go.live
    loaded := fun id => (addrAt id).symm ▸ ctx.mapped (.multiply id)
    executeCode := executable
    codeValid := fun id => (img id).symm ▸ c.codeValid (.multiply id)
    leftValid := l.symm ▸ a.valid valid
    rightValid := r.symm ▸ b.valid valid,
    outputValid := d.symm ▸ (Operand.work i).valid valid
    stackValid := f.symm ▸ child_frame_valid c (by decide)
    linkValid := link.symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by change 1160 + 8 ≤ 1704; decide)
    poolValid := fun op => (pool op).symm ▸ c.arithmeticValid op
    stackCode := fun id p h => c.separated p (.inr (allStack p (f ▸ h.1))) (.inl ⟨.multiply id, img id ▸ h.2⟩)
    outputCode := fun id p h => c.separated p (outputStack p (d ▸ h.1)) (.inl ⟨.multiply id, img id ▸ h.2⟩)
    stackLeft := by rw [f, l]; exact fun p h => a.outsideChild valid h.2 (spill p h.1)
    stackRight := by rw [f, r]; exact fun p h => b.outsideChild valid h.2 (spill p h.1),
    stackOutput := by rw [f, d]; exact fun p h => (Operand.work i).outsideChild valid h.2 (spill p h.1)
    stackLink := by rw [f]; exact child_frame_separate c go (by decide)
    stackPool := by intro op; rw [f, pool]; exact fun p h => c.separated p (.inr (allStack p h.1)) (.inr (.inl ⟨op, h.2⟩))
    outputLink := by
      rw [d]
      exact fun p h => (Operand.work i).outsideChild valid h.1 (link_inside (c := c) go p h.2)
    outputPool := by intro op; rw [d, pool]; exact fun p h => c.separated p (outputStack p h.1) (.inr (.inl ⟨op, h.2⟩))
    outputLeft := by rw [d, l]; exact Operand.disjoint valid fresh.1
    outputRight := by rw [d, r]; exact Operand.disjoint valid fresh.2,
    readLeft := l.symm ▸ read_operand c a
    readRight := r.symm ▸ read_operand c b,
    readStack := fun p h => c.readStack p (allStack p (f ▸ h))
    writeStack := fun p h => c.writeStack p (allStack p (f ▸ h))
    readPool := fun op => (pool op).symm ▸ arithmetic_read c op
    readLink := fun p h => c.readStack p (child_inside c p (link_inside (c := c) go p h))
    writeOutput := d.symm ▸ write_operand c i

    leftCanonical := by rw [l]; rw [← read_value] at aCan; exact aCan
    rightCanonical := by rw [r]; rw [← read_value] at bCan; exact bCan,
    leftAligned := l.symm ▸ operand_aligned c a
    rightAligned := r.symm ▸ operand_aligned c b,
    outputAligned := d.symm ▸ operand_aligned c (.work i)
    stackAligned := nested_stack_aligned c go
    returnCanonical := continuation_canonical c go member
    localCanonical := ?_
    calleeCanonical := ?_
    modulusValue := fun op => (congrArg Region.base (pool op)).symm ▸ arithmetic_match c ctx op
    inverseValue := by rw [pool]; exact arithmetic_inverse c ctx
  }
  · intro site
    have bound : site.x86Offset + 5 < byteLength (imageBytes hasADX .wrapper) := by
      cases mode : hasADX <;> cases site <;> (try simp only [mode]) <;> decide +kernel
    exact (executable .wrapper _ bound).1
  · have image_zero (id : ImageId) (fit : 0 < byteLength (imageBytes hasADX id)) :
        canonical (imageAddress hasADX s.rip id) = true := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using (executable id 0 fit).1
    have scalar : canonical (Crypto.BlsFp2MulStandard.X86_64.callee hasADX .cross s.rip) = true := by
      cases mode : hasADX
      · have fit : 0 < byteLength (imageBytes hasADX .mul) := by
          simp only [imageBytes, Crypto.BlsFp2SquareStandard.X86_64.imageBytes, mode, if_false, if_true]
          have firstByte : Crypto.BlsFpMul.Standard.x86Instructions =
              #[0x53] :: Crypto.BlsFpMul.Standard.x86Instructions.tail := rfl
          rw [firstByte]
          change 0 < (0x53 :: List.flatMap Array.toList Crypto.BlsFpMul.Standard.x86Instructions.tail).length
          exact Nat.zero_lt_succ _
        have atImage := image_zero .mul fit
        simpa only [imageAddress, mode] using atImage
      · have fit : 0 < byteLength (imageBytes hasADX .adx) := by
          simp only [imageBytes, Crypto.BlsFp2SquareStandard.X86_64.imageBytes, mode, if_false, if_true]
          have firstByte : Crypto.BlsFpMul.Standard.x86ADXInstructions =
              #[0x53] :: Crypto.BlsFpMul.Standard.x86ADXInstructions.tail := rfl
          rw [firstByte]
          change 0 < (0x53 :: List.flatMap Array.toList Crypto.BlsFpMul.Standard.x86ADXInstructions.tail).length
          exact Nat.zero_lt_succ _
        have atImage := image_zero .adx fit
        simpa only [imageAddress, mode] using atImage
    intro site
    cases site with
      | leftSum | rightSum => exact image_zero .add (by change 0 < Nat.succ _; omega)
      | crossMinusLow | imaginary | real => exact image_zero .sub (by change 0 < Nat.succ _; omega)
      | cross | low | high => exact scalar

theorem multiply_execution {base : Val} (c : Invocation base) {s : Cpu} {off : Nat}
    (ctx : Context c.cpu s) (i : Fin 11) (a b : Operand)
    (go : Entered c.cpu s ⟨i, .multiply a b⟩ off)
    (member : (⟨i, .multiply a b⟩, off) ∈ stages) (fresh : Operand.work i ≠ a ∧ Operand.work i ≠ b)
    (aCan : reduced (read (layout c.cpu) s.mem a))
    (bCan : reduced (read (layout c.cpu) s.mem b)) :
    let child := clipped (multiply_resources c ctx i a b go member fresh aCan bCan)
    let out := complete hasADX s
    ∃ events, ChildResult c s out ⟨i, .multiply a b⟩ events ∧
      CallObservation hasADX s child.authority events := by
  let source := multiply_resources c ctx i a b go member fresh aCan bCan
  let child := clipped source
  let out := complete hasADX s
  have cpu : child.cpu = s := rfl
  obtain ⟨events, walk, result, observed⟩ := full_execution child
  have lifted := weaken_replay (clipped_subset source) walk
  rw [cpu] at lifted observed
  have loc : s.rip = (anchor c.cpu (if hasADX then x86ShaMulDelta else x86MulDelta)).rip := go.pc
  have path : Path c.cpu c.authority s events out := by
    simpa only [List.append_nil] using Path.multiply loc lifted (.nil out)
  have output := go.arg2 (.work i) rfl
  have outside (p : Val) (outStack : ¬(layout c.cpu).child.Contains p)
      (outTemp : ¬((Operand.work i).region (layout c.cpu)).Contains p) :
      (byteView out.mem).cells p = (byteView s.mem).cells p := by
    apply Crypto.BlsFp2MulStandard.X86_64.outer_frame walk child.scopeAuthority
    rw [cpu]
    intro h
    rcases h with dst | stack
    · apply outTemp
      change (⟨s.regs.get .rdx, 96⟩ : Region).Contains p at dst
      rw [output] at dst
      exact dst
    · exact outStack (child_frame_inside c (n := 312) (by decide) p
        ((show Crypto.BlsFp2MulStandard.X86_64.stackRegion s = childFrame c.cpu 312 from child_frame_at go (by decide)) ▸ stack))
  have after : Context c.cpu out := ctx.advance (c := c) (fun p offScope => outside p
    (fun stack => offScope (.inr (child_inside c p stack)))
    (fun writes => offScope (output_exclusive c i p writes)))
  refine ⟨events, ⟨path, after, ⟨?_, ?_⟩, outside, result.returns, result.stack, result.saved, result.live⟩, observed⟩
  · have aReady := aCan
    rw [← read_value] at aReady
    have bReady := bCan
    rw [← read_value] at bReady
    have answer := result.value
    have same (p : Val) (m : Arm64.Memory) : BlsFp2Mul.coeffs m p = readFp2 m p := rfl
    rw [cpu] at answer
    change (BlsFp2Mul.coeffs (byteView out.mem) (s.regs.get .rdx)).values = _ at answer
    rw [same, output] at answer
    change _ = BlsFp2MulStandard.ethlibReference
      (BlsFp2Mul.coeffs (byteView s.mem) (s.regs.get .rdi)).bytes
      (BlsFp2Mul.coeffs (byteView s.mem) (s.regs.get .rsi)).bytes at answer
    rw [same, same, go.arg0 a rfl, go.arg1 b rfl,
      BlsFp2MulStandard.ethlib_agreement _
      _ (by rw [BlsFp2Add.Coefficients.bytes, ofLE_words]; exact aReady.1)
      (by rw [BlsFp2Add.Coefficients.bytes, ofLE_words]; exact aReady.2)
      (by rw [BlsFp2Add.Coefficients.bytes, ofLE_words]; exact bReady.1)
      (by rw [BlsFp2Add.Coefficients.bytes, ofLE_words]; exact bReady.2)] at answer
    rw [← product_reference] at answer
    simp only [BlsFp6MulV.representative, BlsFp2Add.Coefficients.bytes, ofLE_words] at answer
    simp only [Operation.concrete, ← read_value]
    exact answer
  · intro arg apart
    exact preserved_read (valid_layout c) apart.symm outside

end Crypto.BlsFp12CyclotomicSquareStandard.X86_64
