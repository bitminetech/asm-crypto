import Proofs.BlsFp12CyclotomicPow.RISCVChildContext
import Proofs.BlsFp12CyclotomicPow.X86Square

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace Crypto.BlsFp12CyclotomicPow.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFp12Conjugate (slice_inside slice_valid slices_disjoint)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp12CyclotomicPow.X86_64 (square_canonical)
open Crypto.BlsFp12CyclotomicSquareStandard.RISCV64
  (inputArea outputArea layout frame scope arithmeticPool constants)

theorem square_pool (s child : CPU) (pc : child.pc = (squareAnchor s).pc) (op : BlsFp2MulStandard.Operation) :
    arithmeticPool child op = constantRegion s (.squarePool op) := by
  cases op <;>
    simp only [constantRegion, arithmeticPool, BlsFp2MulStandard.RISCV64.constants,
      BlsFp12CyclotomicSquareStandard.RISCV64.anchor, pc]

theorem square_inputs (s child : CPU) (src : child.reg 10#5 = (resultRegion s).base) (b : Bool) :
    inputArea child b = BlsFp12Conjugate.slice (resultRegion s) (if b then 288 else 0) 288 := by
  cases b
  · change (⟨child.reg 10#5,288⟩ : Region) = ⟨(resultRegion s).base+0#64,288⟩
    rw [src, BitVec.add_zero]
  · change (⟨child.reg 10#5+288#64,288⟩ : Region) = _
    rw [src]
    rfl

noncomputable def square_invocation {base : Addr} (c : Invocation base) (child : CPU)
    (pc : child.pc = (squareAnchor c.cpu).pc) (f : ChildContext c.cpu child)
    (src : child.reg 10#5 = (resultRegion c.cpu).base)
    (dst : child.reg 11#5 = (scratch c.cpu).base)
    (good : BlsFp12Mul.isCanonical child.mem (resultRegion c.cpu).base) :
    BlsFp12CyclotomicSquareStandard.RISCV64.Invocation (squareAnchor c.cpu).pc := by
  have output : outputArea child = scratch c.cpu := by
    change (⟨child.reg 11#5,576⟩ : Region) = _
    rw [dst]
    rfl
  have inputs (b : Bool) (p : Addr) (h : (inputArea child b).Contains p) : (resultRegion c.cpu).Contains p := by
    rw [square_inputs _ _ src] at h
    exact slice_inside _ (if b then 288 else 0) 288 c.resultValid
      (by cases b <;> change _ ≤ 576 <;> decide) (by decide) p h
  have out (p : Addr) (h : (outputArea child).Contains p) : (stack c.cpu).Contains p := by
    rw [output] at h
    exact scratch_inside c p h
  have work (p : Addr) (h : (frame child).Contains p) : (stack c.cpu).Contains p := by
    rw [squareStack_slice f.sp] at h
    exact slice_inside _ 1264 1840 c.stackValid (by change _ ≤ 3728; decide) (by decide) p h
  have imageEq (i : BlsFp12CyclotomicSquareStandard.RISCV64.Image) :
      i.region child = text c.cpu (.square i) := by
    unfold BlsFp12CyclotomicSquareStandard.RISCV64.Image.region
    rw [square_image _ _ pc]
    rfl
  have ctx := f.ctx
  have placed := ctx.placed c
  have pool := square_pool _ _ pc
  refine {
    cpu := child, pc := pc, mapped := ⟨?_,?_,?_⟩, placement := ?_, returnAligned := f.link
    stackAvailable := Nat.le_trans (by change 1840 ≤ 3104; decide) (child_available c f)
    stackAligned := child_aligned c f
    stackRAM := by rw [squareStack_slice f.sp]; exact c.stackRAM.offset (k := 1264) (size := 1840) (by decide) (by decide)
    input := ?_, output := output.symm ▸ scratch_window c
    arithmetic := fun op => (pool op).symm ▸ constant_window c (.squarePool op)
    arithmeticMatch := fun op => by rw [pool]; exact ctx.modulus c true op
    arithmeticInverse := by rw [pool]; exact ctx.inverse c true
    inputOutput := fun b p h => c.stackResult p ⟨out p h.2, inputs b p h.1⟩
    inputStack := fun b p h => c.stackResult p ⟨work p h.2, inputs b p h.1⟩
    outputStack := ?_, separated := ?_
    readInput := fun b p h => ctx.byte_read c.resultValid (by change 576 % 8 = 0; decide) c.readResult p (inputs b p h)
    readStack := fun p h => ctx.byte_read c.stackValid (by change 3728 % 8 = 0; decide) c.readStack p (work p h)
    writeStack := fun p h => ctx.byte_write c.stackValid (by change 3728 % 8 = 0; decide) c.writeStack p (work p h)
    readOutput := fun p h => ctx.byte_read c.stackValid (by change 3728 % 8 = 0; decide) c.readStack p (out p h)
    writeOutput := fun p h => ctx.byte_write c.stackValid (by change 3728 % 8 = 0; decide) c.writeStack p (out p h)
    readConstants := ?_, inputReduced := ?_
    ambient := parameters c.cpu, ambientIncludes := ?_, ambientConstantReadOnly := ?_
    permissions := c.permissions.preserved ctx.permissions }
  · intro i; rw [square_image _ _ pc]; exact placed.image (.square i)
  · intro i; rw [square_image _ _ pc]; exact placed.execute (.square i)
  · intro i; rw [square_image _ _ pc]; exact placed.even (.square i)
  · intro i; rw [square_image _ _ pc]
    exact ⟨(c.placement (.square i)).window,placed.execute (.square i),(c.placement (.square i)).packed⟩
  · intro b
    refine ⟨?_,?_,?_⟩
    · rw [square_inputs _ _ src]
      exact slice_valid _ _ _ c.resultValid (by cases b <;> change _ ≤ 576 <;> decide) (by decide)
    · change (if b then child.reg 10#5 + 288#64 else child.reg 10#5).toNat % 8 = 0
      rw [src]
      split
      · rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,c.alignedResult]
        decide
      · exact c.alignedResult
    · rw [square_inputs _ _ src]
      exact c.resultRAM.offset (k := if b then 288 else 0) (size := 288) (by cases b <;> decide) (by decide)
  · rw [output,squareStack_slice f.sp]
    exact fun p h => slices_disjoint _ 1264 1840 3104 576 c.stackValid
      (by decide) (by change _ ≤ 3728; decide) (by decide) (by decide) p ⟨h.2,h.1⟩
  · intro p ex sh
    have st := ex.elim (out p) (work p)
    rcases sh with ⟨i,h⟩|⟨op,h⟩|⟨b,h⟩
    · rw [imageEq] at h; exact c.stackCode _ p ⟨st,h⟩
    · rw [pool] at h; exact c.stackConstants _ p ⟨st,h⟩
    · exact c.stackResult p ⟨st,inputs b p h⟩
  · rintro p ⟨op,h⟩
    rw [pool] at h
    exact constant_read c ctx _ p h
  · rintro ⟨b,i⟩
    change (readFp2 child.mem
      ((if b then child.reg 10#5 + 288#64 else child.reg 10#5) +
       BitVec.ofNat 64 (96 * i.val))).canonical
    rw [src]
    cases b <;> fin_cases i <;>
      simp only [Bool.false_eq_true,if_false,if_true,BitVec.add_assoc]
    · exact square_canonical child.mem (resultRegion c.cpu).base good 0
    · exact square_canonical child.mem (resultRegion c.cpu).base good 1
    · exact square_canonical child.mem (resultRegion c.cpu).base good 2
    · exact square_canonical child.mem (resultRegion c.cpu).base good 3
    · exact square_canonical child.mem (resultRegion c.cpu).base good 4
    · exact square_canonical child.mem (resultRegion c.cpu).base good 5
  · rintro p ((⟨i,h⟩|⟨op,h⟩|⟨b,h⟩)|(h|h))
    · rw [imageEq] at h; exact .inl (.inl ⟨_,h⟩)
    · rw [pool] at h; exact .inl (.inr (.inl ⟨_,h⟩))
    · exact .inr (.inl (inputs b p h))
    · exact .inr (.inr (out p h))
    · exact .inr (.inr (work p h))
  · rintro p ⟨op,h⟩ w
    rw [pool] at h
    exact w.elim (fun x => c.resultConstants _ p ⟨x,h⟩) (fun x => c.stackConstants _ p ⟨x,h⟩)

end Crypto.BlsFp12CyclotomicPow.RISCV64
