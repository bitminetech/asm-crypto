import Proofs.BlsMiller.X86Call
import Proofs.BlsG2Double.Representation
import Proofs.BlsFp2MulFpStandard.X86Equal

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 820000

namespace Crypto.BlsMiller.X86_64.scale
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 Event savedReg)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (disclosure_region_offset)
open Crypto.BlsFp2MulFpStandard.X86_64
  (Run childBase wrapperRegion scalarRegion pool left right dst frame outerLink native
    lane coefficientValues resultWords build_run events)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp2MulFpStandard.X86_64 (scalarImage)

omit [FeatureProfile] in
private theorem words_eq (s : Cpu) (b : Val) : memoryWords s b = readWords (byteView s.mem) b := by
  simp only [memoryWords, readWords, byteView_read64]

def operation (upper : Bool) : BlsMiller.Op := if upper then .scaleY else .scaleX

variable {upper : Bool} {k : Bool} {start s : Cpu} {a : Authority} {l : Layout} {own : Nat} {lhs rhs dest : Slot}

def invocation (c : Call k start a l own s ⟨operation upper,lhs,rhs,dest⟩)
    (aligned : (arithmeticPool k start .multiply).base.toNat % 8 = 0) :
    Crypto.BlsFp2MulFpStandard.X86_64.Call hasADX (anchor k start .scaleX).rip := by
  have d : dst s = l.slot dest := by
    change (⟨s.regs.get .rdx,96⟩ : Region) = _
    rw [show s.regs.get .rdx = (l.slot dest).base from (by cases upper <;> exact c.output)]
    rfl
  have x : left s = l.slot lhs := by
    change (⟨s.regs.get .rdi,96⟩ : Region) = _
    rw [show s.regs.get .rdi = (l.slot lhs).base from c.first]
    rfl
  have y : right s = scalarSlot l upper := by
    unfold right
    rw [show s.regs.get .rsi = (scalarSlot l upper).base by
      cases upper
      · simpa [scalarSlot,BlsFp12Conjugate.slice,Layout.scalar] using
          (show s.regs.get .rsi = l.p from c.secondArg)
      · exact c.secondArg]
    rfl
  have f : frame s = below l 88 8 := c.frame 88
  have room := c.fits (by decide : 88 ≤ 312)
  have b := c.ctx.bounds
  have v := b.space.valid
  have rights := c.stack_rights (by decide : 88 ≤ 312) (by decide)
  have q : outerLink s = below l 8 0 := c.link_region
  have wrap : wrapperRegion (anchor k start .scaleX).rip = extent start (.piece (k:=k) .scale .wrapper) := by
    exact congrArg (Region.mk (anchor k start .scaleX).rip) (Crypto.BlsFp2MulFpStandard.X86_64.wrapper_code_size hasADX).symm
  have inner : scalarRegion hasADX (anchor k start .scaleX).rip = extent start (.piece (k:=k) .scale (scalarImage hasADX)) := by
    cases ‹FeatureProfile› with
    | mk fast => cases fast <;> rfl
  have pc : s.rip = (anchor k start .scaleX).rip := by
    cases upper
    · exact c.pc
    · rw [← scale_anchor]; exact c.pc
  have table : pool hasADX (anchor k start .scaleX).rip = arithmeticPool k start .multiply := by
    rw [← pc]
    exact scaleX_table pc
  have spans (image : Image k) (p : Val) (hit : (extent start image).Contains p) :
      X86.canonical p = true ∧ a.executable p := by
    obtain ⟨i, addr⟩ := disclosure_region_offset _ _ hit
    rw [addr]
    exact (c.ctx.codeRights image).code i.val i.isLt
  refine {
    cpu := s
    authority := a
    pc := pc
    live := c.live
    wrapperLoaded := c.ctx.code (.piece .scale .wrapper)
    scalarLoaded := by
      have code := c.ctx.code (.piece .scale (scalarImage hasADX))
      revert code
      cases ‹FeatureProfile› with
      | mk fast => cases fast <;> exact fun h => h
    wrapperExtent := wrap.symm ▸ b.codeValid _
    scalarExtent := inner.symm ▸ b.codeValid _
    poolExtent := table.symm ▸ b.arithmeticValid .multiply
    stackExtent := by rw [f]; exact b.space.below_valid room (by decide)
    leftExtent := by rw [x]; exact Layout.slot_valid v c.ports.left
    rightExtent := by rw [y]; exact scalar_fits v upper
    dstExtent := by rw [d]; exact Layout.slot_valid v c.ports.output
    linkExtent := by rw [q]; exact b.space.below_valid c.link_fits (by decide)
    stackNoWrap := by
      have eight : (8#64).toNat = 8 := rfl
      have free := b.space.room room
      rw [c.stack, BitVec.toNat_sub_of_le (by simp only [BitVec.le_def]; omega)]
      omega
    alignedSP := c.stack_aligned
    alignedLeft := by rw [x]; exact b.aligned.slot lhs
    alignedRight := by rw [y]; exact b.aligned.component upper
    alignedOut := by rw [d]; exact b.aligned.slot dest
    canonicalReturn := c.link
    outputLeft := by rw [d,x]; exact c.ports.leftSep
    outputRight := by rw [d,y]; exact fun p h =>
      Layout.scalar_separate v c.ports.output c.ports.writable p ⟨scalar_inside v upper p h.2,h.1⟩
    outputWrapper := by rw [d,wrap]; exact c.fixed (b.codeFixed _)
    outputScalar := by rw [d,inner]; exact c.fixed (b.codeFixed _)
    outputPool := by rw [d,table]; exact c.fixed (b.arithmeticFixed _)
    outputLink := by rw [d,q]; exact c.output_link
    stackLeft := by rw [f,x]; exact b.space.below_slot room (by decide) c.ports.left
    stackRight := by rw [f,y]; exact b.space.below_scalar room (by decide) upper
    stackDst := by rw [f,d]; exact b.space.below_slot room (by decide) c.ports.output
    stackWrapper := by rw [f,wrap]; exact b.space.below_fixed room (by decide) (b.codeFixed _)
    stackScalar := by rw [f,inner]; exact b.space.below_fixed room (by decide) (b.codeFixed _)
    stackPool := by rw [f,table]; exact b.space.below_fixed room (by decide) (b.arithmeticFixed _)
    stackLink := by rw [f,q]; exact b.space.below_link room (by decide)
    execWrapper := by rw [wrap]; exact spans _
    execScalar := by rw [inner]; exact spans _
    readLeft := by rw [x]; exact c.ctx.memory.read_slot c.ports.left c.leftRead
    readRight := by rw [y]; exact c.ctx.memory.read_scalar upper
    readPool := by rw [table]; exact c.ctx.readArithmetic _
    readFrame := by rw [f]; exact rights.1
    readLink := by rw [q]; exact c.read_link
    writeFrame := by rw [f]; exact rights.2
    writeOut := by rw [d]; exact c.ctx.memory.write_slot c.ports.output c.ports.writable
    modulusMatches := by rw [words_eq, table]; exact c.ctx.arithmetic .multiply
    canonicalLeft := ?_
    canonicalRight := ?_
    alignedPool := by rw [table]; exact aligned
    inverseMatches := by rw [table]; exact c.ctx.inverse
  }
  · intro hi
    rw [words_eq, x]
    cases hi
    · change (readWords (byteView s.mem) ((l.slot lhs).base + 0#64)).value < _
      rw [BitVec.add_zero]
      exact c.operands.left.1
    · exact c.operands.left.2
  · rw [words_eq,y]
    cases upper
    · simp only [scalarSlot,BlsFp12Conjugate.slice,Layout.scalar,Bool.false_eq_true,if_false,
        BitVec.add_zero]
      exact c.operands.scalar.1
    · exact c.operands.scalar.2

#print axioms invocation

attribute [local irreducible] native

theorem execution (c : Call k start a l own s ⟨operation upper,lhs,rhs,dest⟩)
    (aligned : (arithmeticPool k start .multiply).base.toNat % 8 = 0) :
    let child := invocation c aligned
    let out := native hasADX (anchor k start .scaleX).rip s
    ∃ head low middle high tail, Run child head low middle high tail ∧
      Returns k start a l s ⟨operation upper,lhs,rhs,dest⟩ (events child head low middle high tail) out := by
  let child := invocation c aligned
  let out := native hasADX (anchor k start .scaleX).rip s
  have cpu : child.cpu = s := rfl
  have auth : child.authority = a := rfl
  obtain ⟨head, low, middle, high, tail, run⟩ := build_run child
  have serial := run.serial
  have verified := run.verified_result out.mem (by simp only [cpu]; exact fun _ _ => rfl)
  have route : Path k start a s (events child head low middle high tail) out := by
    have replay := serial.1
    rw [cpu, auth] at replay
    rw [← List.append_nil (events child head low middle high tail)]
    exact Path.piece .scale replay (.nil _)
  have d : dst s = l.slot dest := by
    change (⟨s.regs.get .rdx,96⟩ : Region) = _
    rw [show s.regs.get .rdx = (l.slot dest).base from (by cases upper <;> exact c.output)]
    rfl
  have x : left s = l.slot lhs := by
    change (⟨s.regs.get .rdi,96⟩ : Region) = _
    rw [show s.regs.get .rdi = (l.slot lhs).base from c.first]
    rfl
  have y : right s = scalarSlot l upper := by
    unfold right
    rw [show s.regs.get .rsi = (scalarSlot l upper).base by
      cases upper
      · simpa [scalarSlot,BlsFp12Conjugate.slice,Layout.scalar] using
          (show s.regs.get .rsi = l.p from c.secondArg)
      · exact c.secondArg]
    rfl
  have f : frame s = below l 88 8 := c.frame 88
  have room := c.fits (by decide : 88 ≤ 312)
  refine ⟨head, low, middle, high, tail, run, route, ⟨c.ports.output,c.ports.writable,?_,?_⟩, ?_, ?_, ?_, ?_⟩
  · have values := verified.value
    rw [cpu, d, x, y] at values
    change coefficientValues out (l.slot dest) = _ at values
    have e (region : Region) :
        coefficientValues out region = (Crypto.BlsFp6Neg.readFp2 (byteView out.mem) region.base).values := by
      unfold coefficientValues
      simp only [words_eq, lane, Crypto.HMACSHA256.regionSlice,
        Crypto.BlsFp2MulFpStandard.X86_64.offset, Bool.false_eq_true, if_false]
      simp [Crypto.BlsFp6Neg.readFp2, Crypto.BlsFp2Add.Coefficients.values]
    have words (region : Region) :
        resultWords s region = (Crypto.BlsFp6Neg.readFp2 (byteView s.mem) region.base).bytes := by
      unfold resultWords
      simp only [words_eq, lane, Crypto.HMACSHA256.regionSlice,
        Crypto.BlsFp2MulFpStandard.X86_64.offset, Bool.false_eq_true, if_false]
      simp [Crypto.BlsFp6Neg.readFp2, Crypto.BlsFp2Add.Coefficients.bytes]
    rw [e, words, words_eq] at values
    have bound : (readWords (byteView s.mem) (scalarSlot l upper).base).value < BlsFpNeg.modulus := by
      cases upper
      · simp only [scalarSlot,BlsFp12Conjugate.slice,Layout.scalar,Bool.false_eq_true,if_false,
          BitVec.add_zero]
        exact c.operands.scalar.1
      · exact c.operands.scalar.2
    rw [Crypto.BlsFp2MulFpStandard.ethlib_agreement _ _
      (by rw [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words]; exact c.operands.left.1)
      (by rw [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words]; exact c.operands.left.2)
      (by rw [Crypto.BlsFpNeg.ofLE_words]; exact bound),
      ← scale_reference, BlsG2Double.bytes_value, BlsFpNeg.ofLE_words] at values
    cases upper
    · simp only [scalarSlot,BlsFp12Conjugate.slice,Layout.scalar,Bool.false_eq_true,if_false,
        BitVec.add_zero] at values
      exact values
    · exact values
  · intro p awayChild away
    have same := serial.2 p (by
      change ¬((frame child.cpu).Contains p ∨ (dst child.cpu).Contains p)
      rw [cpu, f, d]
      exact fun hit => hit.elim (fun h => awayChild (c.ctx.bounds.space.below_spill room (by decide) p h)) away)
    rw [cpu] at same
    exact congrArg (fun value => some (none, value)) same
  · simpa only [cpu, outerLink] using verified.returns
  · simpa only [cpu] using verified.live
  · simpa only [cpu] using verified.stack
  · intro i
    simpa only [cpu] using verified.saved i

#print axioms execution

end Crypto.BlsMiller.X86_64.scale
