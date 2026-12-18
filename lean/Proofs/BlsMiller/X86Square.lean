import Proofs.BlsMiller.X86Call
import Proofs.BlsG2Double.Representation
import Proofs.BlsFp2SquareStandard.X86Equal

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace Crypto.BlsMiller.X86_64.square
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX weaken_replay)
open Crypto.BlsG2Double (bytes_value square_reference)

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

variable {k : Bool} {start s : Cpu} {a : Authority} {l : Layout} {own : Nat} {lhs rhs dest : Slot}

def resources (c : Call k start a l own s ⟨.square,lhs,rhs,dest⟩) (reload : dest.bank ≠ .line) :
    Crypto.BlsFp2SquareStandard.X86_64.Resources hasADX (anchor k start .square).rip := by
  have b := c.ctx.bounds
  have v := b.space.valid
  have room := c.fits (Nat.le_refl 312)
  have rights := c.stack_rights (Nat.le_refl 312) (by decide)
  have pc : s.rip = (anchor k start .square).rip := c.pc
  have output : s.regs.get .rsi = (l.slot dest).base := c.output
  have d : Crypto.BlsFp2SquareStandard.X86_64.outputRegion s = l.slot dest := by
    change (⟨s.regs.get .rsi, 96⟩ : Region) = _
    rw [output]
    rfl
  have f : Crypto.BlsFp2SquareStandard.X86_64.stackRegion s = below l 312 8 := c.frame 312
  have link : Crypto.BlsFp2SquareStandard.X86_64.linkRegion s = below l 8 0 := c.link_region
  have pool := square_table pc
  have img (id : ImageId) : Crypto.BlsFp2SquareStandard.X86_64.imageRegion hasADX s id =
      extent start (.piece (k:=k) .square id) := by
    unfold Crypto.BlsFp2SquareStandard.X86_64.imageRegion
    rw [pc]
    rfl
  have addrAt (id : ImageId) : imageAddress hasADX s.rip id =
      (Image.piece (k:=k) .square id).addr start := congrArg Region.base (img id)
  have executable (id : ImageId) (j : Nat) (fit : j < byteLength (imageBytes hasADX id)) :
      X86.canonical (imageAddress hasADX s.rip id + BitVec.ofNat 64 j) = true ∧
        a.executable (imageAddress hasADX s.rip id + BitVec.ofNat 64 j) :=
    (addrAt id).symm ▸ (c.ctx.codeRights (.piece .square id)).code j fit
  have x : Crypto.BlsFp2SquareStandard.X86_64.inputRegion s = l.slot lhs := by
    change (⟨s.regs.get .rdi, 96⟩ : Region) = _
    rw [show s.regs.get .rdi = (l.slot lhs).base from c.first]
    rfl
  refine {
    cpu := s
    authority := a
    pc := pc
    live := c.live
    loaded := fun id => (addrAt id).symm ▸ c.ctx.code (.piece .square id)
    executeCode := executable
    codeValid := fun id => (img id).symm ▸ b.codeValid (.piece .square id)
    inputValid := by rw [x]; exact Layout.slot_valid v c.ports.left
    stackInput := by rw [f,x]; exact b.space.below_slot room (by decide) c.ports.left
    aliases := by rw [d,x]; exact c.ports.leftSep
    readInput := by rw [x]; exact c.ctx.memory.read_slot c.ports.left c.leftRead
    inputCanonical := by rw [x]; exact c.operands.left
    inputAligned := by rw [x]; exact b.aligned.slot lhs
    reloadHigh := by
      rw [output]
      exact fun p h => c.ctx.memory.read_slot c.ports.output reload p (slice_inside _ 48 48
        (Layout.slot_valid v c.ports.output) (by change 48 + 48 ≤ 96; decide) (by decide) p h)
    outputValid := by rw [d]; exact Layout.slot_valid v c.ports.output
    stackValid := by rw [f]; exact b.space.below_valid room (by decide)
    linkValid := by rw [link]; exact b.space.below_valid c.link_fits (by decide)
    poolValid := fun op => (pool op).symm ▸ b.arithmeticValid (squareOperation op)
    stackCode := by intro id; rw [f,img]; exact b.space.below_fixed room (by decide) (b.codeFixed _)
    outputCode := by intro id; rw [d,img]; exact c.fixed (b.codeFixed _)
    stackOutput := by rw [f,d]; exact b.space.below_slot room (by decide) c.ports.output
    stackLink := by rw [f,link]; exact b.space.below_link room (by decide)
    stackPool := by intro op; rw [f,pool op]; exact b.space.below_fixed room (by decide) (b.arithmeticFixed _)
    outputLink := by rw [d,link]; exact c.output_link
    outputPool := by intro op; rw [d,pool op]; exact c.fixed (b.arithmeticFixed _)
    readStack := by rw [f]; exact rights.1
    writeStack := by rw [f]; exact rights.2
    readPool := fun op => (pool op).symm ▸ c.ctx.readArithmetic (squareOperation op)
    readLink := by rw [link]; exact c.read_link
    writeOutput := by rw [d]; exact c.ctx.memory.write_slot c.ports.output c.ports.writable
    outputAligned := by rw [d]; exact b.aligned.slot dest
    stackAligned := c.stack_aligned
    returnCanonical := c.link
    localCanonical := ?_
    calleeCanonical := ?_
    modulusValue := fun op => (congrArg Region.base (pool op)).symm ▸ c.ctx.arithmetic (squareOperation op)
    inverseValue := by rw [pool]; exact c.ctx.inverse
  }
  · intro site
    have bound : site.x86Offset + 5 < byteLength (imageBytes hasADX .wrapper) := by
      cases mode : hasADX <;> cases site <;> decide +kernel
    exact (executable .wrapper _ bound).1
  · have image_zero (id : ImageId) (fit : 0 < byteLength (imageBytes hasADX id)) :
        X86.canonical (imageAddress hasADX s.rip id) = true := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using (executable id 0 fit).1
    have scalar : X86.canonical (x86Callee .cross s.rip) = true := by
      cases mode : hasADX
      · have fit : 0 < byteLength (imageBytes hasADX .mul) := by
          simp only [imageBytes, mode]
          have firstByte : Crypto.BlsFpMul.Standard.x86Instructions =
              #[0x53] :: Crypto.BlsFpMul.Standard.x86Instructions.tail := rfl
          rw [firstByte]
          change 0 < (0x53 :: List.flatMap Array.toList Crypto.BlsFpMul.Standard.x86Instructions.tail).length
          exact Nat.zero_lt_succ _
        have atImage := image_zero .mul fit
        simpa only [imageAddress, mode] using atImage
      · have fit : 0 < byteLength (imageBytes hasADX .adx) := by
          simp only [imageBytes, mode, if_true]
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

#print axioms resources

theorem execution (c : Call k start a l own s ⟨.square,lhs,rhs,dest⟩) (reload : dest.bank ≠ .line) :
    let child := clipped (resources c reload)
    let out := complete hasADX s
    ∃ events, Returns k start a l s ⟨.square,lhs,rhs,dest⟩ events out ∧
      CallObservation hasADX s child.authority events := by
  let source := resources c reload
  let child := clipped source
  let out := complete hasADX s
  have cpu : child.cpu = s := rfl
  obtain ⟨events, walk, result, observed⟩ := full_execution child
  have lifted := weaken_replay (clipped_subset source) walk
  rw [cpu] at lifted observed
  have loc : s.rip = (anchor k start .square).rip := c.pc
  have path : Path k start a s events out := by
    rw [← List.append_nil events]
    apply Path.piece .square _ (.nil out)
    rw [loc] at lifted
    exact lifted
  have output : s.regs.get .rsi = (l.slot dest).base := c.output
  have x : s.regs.get .rdi = (l.slot lhs).base := c.first
  refine ⟨events,⟨path,⟨c.ports.output,c.ports.writable,?_,?_⟩,?_,?_,?_,?_⟩,observed⟩
  · have answer := result.value
    have same (p : Val) (m : Arm64.Memory) : BlsFp2Mul.coeffs m p = readFp2 m p := rfl
    rw [cpu] at answer
    change (BlsFp2Mul.coeffs (byteView out.mem) (s.regs.get .rsi)).values = _ at answer
    rw [same, output] at answer
    change _ = BlsFp2SquareStandard.ethlibReference
      (BlsFp2Mul.coeffs (byteView s.mem) (s.regs.get .rdi)).bytes at answer
    rw [same, x, BlsFp2SquareStandard.ethlib_agreement _ (by rw [BlsFp2Add.Coefficients.bytes, ofLE_words]; exact c.operands.left.1)
      (by rw [BlsFp2Add.Coefficients.bytes, ofLE_words]; exact c.operands.left.2)] at answer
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
    · apply outStack
      exact c.ctx.bounds.space.below_spill (c.fits (Nat.le_refl 312)) (by decide) p
        (show (below l 312 8).Contains p from c.frame 312 ▸ stack)
  · simpa only [cpu, Crypto.BlsFp2SquareStandard.X86_64.linkRegion] using result.returns
  · simpa only [cpu] using result.live
  · simpa only [cpu] using result.stack
  · intro i
    simpa only [cpu] using result.saved i

#print axioms execution

end Crypto.BlsMiller.X86_64.square
