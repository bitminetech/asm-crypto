import Proofs.BlsG2Double.X86Context
import Proofs.BlsFp2SquareStandard.X86Equal

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG2Double.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event savedReg)
open Crypto.BlsFp6Mul (reduced product_reference)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice slice_inside)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFp2SquareStandard (Operation Site)
open Crypto.BlsFp2SquareStandard.X86_64
  (ImageId imageAddress imageBytes x86Resume x86Callee complete clipped clipped_subset
    full_execution CallObservation readCoefficients)

private def squareOperation : BlsFp2SquareStandard.Operation → BlsFp2MulStandard.Operation
  | .add => .add
  | .subtract => .subtract
  | .multiply => .multiply

private theorem square_pool {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofInt 64 (Callee.delta hasADX .square)) (op : Operation) :
    Crypto.BlsFp2SquareStandard.X86_64.poolRegion hasADX s op = arithmeticPool base (squareOperation op) := by
  cases op <;>
    simp only [Crypto.BlsFp2SquareStandard.X86_64.poolRegion, pc, arithmeticPool, imageAddress,
      x86Callee, Crypto.BlsFpMul.X86_64.StandardCall.poolRegion,
      Crypto.BlsFpMul.X86_64.ADX.poolRegion, BitVec.add_assoc] <;>
    cases h : hasADX <;> (try simp only [h, if_true, if_false]) <;> rfl

def square_resources {base : Val} (c : Invocation base) {s : Cpu}
    (placed : Placed c.cpu s) (ctx : Context base s)
    (i : Fin 5) (a  : Operand)
    (go : Located base c.cpu s ⟨.mul, i, a, a⟩)
    (fresh : (⟨.mul, i, a, a⟩ : Stage).fresh)
    (aCan : reduced (operandValue (layout c.cpu) (byteView s.mem) a))
     :
    Crypto.BlsFp2SquareStandard.X86_64.Resources hasADX (anchor c.cpu .square).rip := by
  have chosen : callee ⟨.mul, i, a, a⟩ = .square := by simp [callee ]
  have addr : s.rip = base + BitVec.ofInt 64 (Callee.delta hasADX .square) := by
    simpa only [calleeAddress, chosen] using go.pc
  have pc : s.rip = (anchor c.cpu .square).rip := by simpa only [anchor, c.pc] using addr
  have regions := short_regions go 312 (by decide)
  have d : Crypto.BlsFp2SquareStandard.X86_64.outputRegion s = workSlot (layout c.cpu) i := by
    simpa only [chosen] using regions.dest
  have l : Crypto.BlsFp2SquareStandard.X86_64.inputRegion s = operandRegion (layout c.cpu) a := regions.left

  have f : Crypto.BlsFp2SquareStandard.X86_64.stackRegion s = shortFrame c.cpu 312 := regions.stack
  have link : Crypto.BlsFp2SquareStandard.X86_64.linkRegion s = callSlot c.cpu := regions.link
  have pool := square_pool addr
  have img (id : ImageId) : Crypto.BlsFp2SquareStandard.X86_64.imageRegion hasADX s id =
      imageRegion c.cpu (.square id) := by
    simp only [Crypto.BlsFp2SquareStandard.X86_64.imageRegion, imageRegion, Image.addr, Image.bytes, pc]
  have addrAt (id : ImageId) : imageAddress hasADX s.rip id = (Image.square id).addr c.cpu :=
    congrArg Region.base (img id)
  have spill (p : Val) (held : (shortFrame c.cpu 312).Contains p) : (layout c.cpu).spill.Contains p :=
    short_inside c 312 (by decide) (by decide) p held
  have allStack (p : Val) (held : (shortFrame c.cpu 312).Contains p) : (stackRegion c.cpu).Contains p :=
    spill_inside c p (spill p held)
  have outputStack (p : Val) (held : (workSlot (layout c.cpu) i).Contains p) : (stackRegion c.cpu).Contains p :=
    work_inside c p (workSlot_inside (layout_valid c) i p held)
  have executable (id : ImageId) (j : Nat) (fit : j < byteLength (imageBytes hasADX id)) :
      canonical (imageAddress hasADX s.rip id + BitVec.ofNat 64 j) = true ∧
        c.authority.executable (imageAddress hasADX s.rip id + BitVec.ofNat 64 j) :=
    (addrAt id).symm ▸ c.executeCode (.square id) j fit
  refine {
    cpu := s
    authority := c.authority
    pc := pc
    live := go.live
    loaded := fun id => (addrAt id).symm ▸ placed.images (.square id)
    executeCode := executable
    codeValid := fun id => (img id).symm ▸ c.codeExtent (.square id)
    inputValid := l.symm ▸ (region_operand c a).1

    outputValid := d.symm ▸ workSlot_valid (layout_valid c) i
    stackValid := f.symm ▸ short_valid c 312 (by decide) (by decide)
    linkValid := link.symm ▸ call_slot_valid c
    poolValid := fun op => (pool op).symm ▸ c.arithmeticValid (squareOperation op)
    stackCode := fun id p h => c.stackCode (.square id) p ⟨allStack p (f ▸ h.1), img id ▸ h.2⟩
    outputCode := fun id p h => c.stackCode (.square id) p ⟨outputStack p (d ▸ h.1), img id ▸ h.2⟩
    stackInput := by rw [f, l]; exact fun p h => fp2_outside_child c a p ⟨spill p h.1, h.2⟩

    stackOutput := by rw [f, d]; exact fun p h => fp2_outside_child c (.temporary i) p ⟨spill p h.1, h.2⟩
    stackLink := by rw [f, link]; exact shortFrame_link c 312 (by decide) (by decide)
    stackPool := by intro op; rw [f, pool op]; exact fun p h => c.stackArithmetic (squareOperation op) p ⟨allStack p h.1, h.2⟩
    outputLink := by
      rw [d, link]
      exact fun p h => fp2_outside_child c (.temporary i) p ⟨short_link_inside c p h.2, h.1⟩
    outputPool := by intro op; rw [d, pool op]; exact fun p h => c.stackArithmetic (squareOperation op) p ⟨outputStack p h.1, h.2⟩
    aliases := by rw [d, l]; exact operand_disjoint c i a fresh.1

    readInput := l.symm ▸ operand_read c a

    readStack := fun p h => c.readStack p (allStack p (f ▸ h))
    writeStack := fun p h => c.writeStack p (allStack p (f ▸ h))
    readPool := fun op => (pool op).symm ▸ c.readArithmetic (squareOperation op)
    readLink := fun p h => c.readStack p (child_slot_borrow c p (link ▸ h))
    writeOutput := d.symm ▸ operand_write c i
    reloadHigh := by
      rw [show s.regs.get .rsi = (workSlot (layout c.cpu) i).base from by simpa only [chosen, if_pos rfl] using go.output]
      exact fun p h => c.readStack p (outputStack p (slice_inside _ 48 48
        (workSlot_valid (layout_valid c) i) (by change 48 + 48 ≤ 96; decide) (by decide) p h))
    inputCanonical := by rw [l]; exact aCan

    inputAligned := l.symm ▸ operand_aligned c a

    outputAligned := d.symm ▸ operand_aligned c (.temporary i)
    stackAligned := nested_stack_aligned c go.stack
    returnCanonical := go.returnCanonical
    localCanonical := ?_
    calleeCanonical := ?_
    modulusValue := fun op => (congrArg Region.base (pool op)).symm ▸ ctx.arithmetic (squareOperation op)
    inverseValue := by rw [pool]; exact ctx.inverse
  }
  · intro site
    have bound : site.x86Offset + 5 < byteLength (imageBytes hasADX .wrapper) := by
      cases mode : hasADX <;> cases site <;> (try simp only [mode]) <;> decide +kernel
    exact (executable .wrapper _ bound).1
  · have image_zero (id : ImageId) (fit : 0 < byteLength (imageBytes hasADX id)) :
        canonical (imageAddress hasADX s.rip id) = true := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using (executable id 0 fit).1
    have scalar : canonical (x86Callee .cross s.rip) = true := by
      cases mode : hasADX
      · have fit : 0 < byteLength (imageBytes hasADX .mul) := by
          simp only [imageBytes, mode, if_false, if_true]
          have firstByte : Crypto.BlsFpMul.Standard.x86Instructions =
              #[0x53] :: Crypto.BlsFpMul.Standard.x86Instructions.tail := rfl
          rw [firstByte]
          change 0 < (0x53 :: List.flatMap Array.toList Crypto.BlsFpMul.Standard.x86Instructions.tail).length
          exact Nat.zero_lt_succ _
        have atImage := image_zero .mul fit
        simpa only [imageAddress, mode] using atImage
      · have fit : 0 < byteLength (imageBytes hasADX .adx) := by
          simp only [imageBytes, mode, if_false, if_true]
          have firstByte : Crypto.BlsFpMul.Standard.x86ADXInstructions =
              #[0x53] :: Crypto.BlsFpMul.Standard.x86ADXInstructions.tail := rfl
          rw [firstByte]
          change 0 < (0x53 :: List.flatMap Array.toList Crypto.BlsFpMul.Standard.x86ADXInstructions.tail).length
          exact Nat.zero_lt_succ _
        have atImage := image_zero .adx fit
        simpa only [imageAddress, mode] using atImage
    intro site
    cases site with
      | sum | imaginary => exact image_zero .add (by change 0 < Nat.succ _; omega)
      | difference => exact image_zero .sub (by change 0 < Nat.succ _; omega)
      | real | cross => exact scalar

theorem square_execution {base : Val} (c : Invocation base) {s : Cpu}
    (placed : Placed c.cpu s) (ctx : Context base s)
    (i : Fin 5) (a  : Operand)
    (go : Located base c.cpu s ⟨.mul, i, a, a⟩)
    (fresh : (⟨.mul, i, a, a⟩ : Stage).fresh)
    (aCan : reduced (operandValue (layout c.cpu) (byteView s.mem) a))
     :
    let child := clipped (square_resources c placed ctx i a   go fresh aCan )
    let out := complete hasADX s
    ∃ events, Path c.cpu c.authority s events out ∧
      StageEffect (layout c.cpu) ⟨.mul, i, a, a⟩ (byteView s.mem) (byteView out.mem) ∧
      out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = (layout c.cpu).work ∧
      out.ms = none ∧ (∀ j : Fin 6, out.regs.get (savedReg j) = s.regs.get (savedReg j)) ∧
      CallObservation hasADX s child.authority events := by
  let source := square_resources c placed ctx i a   go fresh aCan
  let child := clipped source
  let out := complete hasADX s
  have cpu : child.cpu = s := rfl
  obtain ⟨events, walk, result, observed⟩ := full_execution child
  have lifted := weaken_replay (clipped_subset source) walk
  rw [cpu] at lifted observed
  have loc : s.rip = (anchor c.cpu .square).rip := by
    simpa only [anchor, c.pc, calleeAddress, callee, if_pos rfl] using go.pc
  have path : Path c.cpu c.authority s events out := by
    simpa only [List.append_nil] using Path.square loc lifted (.nil out)
  have chosen : callee ⟨.mul, i, a, a⟩ = .square := by simp [callee ]
  have output : s.regs.get .rsi = (workSlot (layout c.cpu) i).base := by
    simpa only [chosen, if_pos rfl, if_neg (by decide : Callee.mul ≠ .square)] using go.output
  refine ⟨events, path, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, observed⟩
  · have answer := result.value
    have same (p : Val) (m : Arm64.Memory) : BlsFp2Mul.coeffs m p = readFp2 m p := rfl
    rw [cpu] at answer
    change (BlsFp2Mul.coeffs (byteView out.mem) (s.regs.get .rsi)).values = _ at answer
    rw [same, output] at answer
    change _ = BlsFp2SquareStandard.ethlibReference
      (BlsFp2Mul.coeffs (byteView s.mem) (s.regs.get .rdi)).bytes at answer
    rw [same, go.left, BlsFp2SquareStandard.ethlib_agreement _ (by rw [BlsFp2Add.Coefficients.bytes, ofLE_words]; exact aCan.1)
      (by rw [BlsFp2Add.Coefficients.bytes, ofLE_words]; exact aCan.2)] at answer
    rw [← square_reference, bytes_value] at answer
    exact answer
  · intro p outStack outTemp
    apply Crypto.BlsFp2SquareStandard.X86_64.outer_frame walk child.scopeAuthority
    rw [cpu]
    intro h
    rcases h with dst | stack
    · apply outTemp
      change (⟨s.regs.get .rsi, 96⟩ : Region).Contains p at dst
      rw [output] at dst
      exact dst
    · exact outStack (short_inside c 312 (by decide) (by decide) p
        (show (shortFrame c.cpu 312).Contains p from short_frame go.stack 312 (by decide) ▸ stack))
  · simpa only [cpu, Crypto.BlsFp2SquareStandard.X86_64.linkRegion] using result.returns
  · have sp := result.stack
    rw [cpu] at sp
    change out.regs.get .rsp = s.regs.get .rsp + 8#64 at sp
    rw [sp, go.stack, BitVec.sub_add_cancel]
  · simpa only [cpu] using result.live
  · intro i
    simpa only [cpu] using result.saved i

end Crypto.BlsG2Double.X86_64
