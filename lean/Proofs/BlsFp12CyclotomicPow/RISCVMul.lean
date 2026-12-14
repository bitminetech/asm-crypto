import Proofs.BlsFp12CyclotomicPow.RISCVChildContext

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFp12Conjugate (slice_inside slice_valid slices_disjoint)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp12MulStandard.RISCV64 (inputArea otherArea outputArea layout frame scope arithmeticPool localPool)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem Context.localMatch {base : Addr} {now : CPU} (c : Invocation base) (ctx : Context c.cpu now) (op : BlsFp12MulStandard.RISCV64.LocalPool) :
    readWords now.mem (constantRegion c.cpu (.localPool op)).base =
      BlsFpNeg.modulusWords := by
  let k : Constant := .localPool op
  let r := constantRegion c.cpu k
  have room : 48 ≤ r.bytes := by cases op <;> first | exact Nat.le_refl 48 | (rename_i b; cases b <;> exact Nat.le_refl 48)
  have word (off : Nat) (fit : off + 8 ≤ 48) :
      now.mem.read64 (r.base + BitVec.ofNat 64 off) =
        c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells _
    intro j
    apply ctx.constant c k
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_region_contains_offset _ (c.constantsValid k)
    change off + j.val < r.bytes
    have := j.isLt
    omega
  rw [← c.localMatch op]
  change readWords now.mem r.base = readWords c.cpu.mem r.base
  unfold readWords
  have zero := word 0 (by decide)
  have same0 : now.mem.read64 r.base = c.cpu.mem.read64 r.base := by simpa using zero
  have same8 : now.mem.read64 (r.base + 8) = c.cpu.mem.read64 (r.base + 8) := word 8 (by decide)
  have same16 : now.mem.read64 (r.base + 16) = c.cpu.mem.read64 (r.base + 16) := word 16 (by decide)
  have same24 : now.mem.read64 (r.base + 24) = c.cpu.mem.read64 (r.base + 24) := word 24 (by decide)
  have same32 : now.mem.read64 (r.base + 32) = c.cpu.mem.read64 (r.base + 32) := word 32 (by decide)
  have same40 : now.mem.read64 (r.base + 40) = c.cpu.mem.read64 (r.base + 40) := word 40 (by decide)
  rw [same0, same8, same16, same24, same32, same40]

theorem multiply_pool (s child : CPU) (pc : child.pc = (multiplyAnchor s).pc) (op : BlsFp2MulStandard.Operation) :
    arithmeticPool child op = constantRegion s (.multiplyPool op) := by
  cases op <;>
    simp only [constantRegion, arithmeticPool, BlsFp12MulStandard.RISCV64.product,
      BlsFp6MulStandard.RISCV64.arithmeticPool, BlsFp2MulStandard.RISCV64.constants,
      BlsFp12MulStandard.RISCV64.anchor, BlsFp6MulStandard.RISCV64.anchor, pc]

theorem local_pool (s child : CPU) (pc : child.pc = (multiplyAnchor s).pc)
    (op : BlsFp12MulStandard.RISCV64.LocalPool) :
    localPool child op = constantRegion s (.localPool op) := by
  cases op <;> simp only [constantRegion, localPool, BlsFp6AddStandard.RISCV64.constants, BlsFp6SubStandard.RISCV64.constants,
    BlsFp2MulNrStandard.RISCV64.constants,BlsFp12MulStandard.RISCV64.rotateAnchor,
    BlsFp12MulStandard.RISCV64.anchor, pc]

set_option maxHeartbeats 1500000 in
noncomputable def multiply_invocation {base : Addr} (c : Invocation base) (child : CPU)
    (pc : child.pc = (multiplyAnchor c.cpu).pc) (f : ChildContext c.cpu child)
    (src : child.reg 10#5 = (scratch c.cpu).base)
    (rhs : child.reg 11#5 = (baseRegion c.cpu).base)
    (dst : child.reg 12#5 = (resultRegion c.cpu).base)
    (good : BlsFp12Mul.isCanonical child.mem (scratch c.cpu).base) :
    BlsFp12MulStandard.RISCV64.Ambient.Call (multiplyAnchor c.cpu).pc := by
  have output : outputArea child = resultRegion c.cpu := by
    change (⟨child.reg 12#5,576⟩ : Region) = _
    rw [dst]
    rfl
  have input : inputArea child = scratch c.cpu := by
    change (⟨child.reg 10#5,576⟩ : Region) = _
    rw [src]
    rfl
  have other : otherArea child = baseRegion c.cpu := by
    change (⟨child.reg 11#5,576⟩ : Region) = _
    rw [rhs]
    rfl
  have work (p : Addr) (h : (frame child).Contains p) : (stack c.cpu).Contains p := by
    rw [multiplyStack_slice f.sp] at h
    exact slice_inside _ 0 3104 c.stackValid (by change _ ≤ 3728; decide) (by decide) p h
  have imageEq (i : BlsFp12MulStandard.RISCV64.Image) :
      i.region child = text c.cpu (.multiply i) := by
    unfold BlsFp12MulStandard.RISCV64.Image.region
    rw [multiply_image _ _ pc]
    rfl
  have ctx := f.ctx
  have placed := ctx.placed c
  have pool := multiply_pool _ _ pc
  have lp := local_pool _ _ pc
  have leftFrame : (inputArea child).Disjoint (frame child) := by
    rw [input,multiplyStack_slice f.sp]
    exact fun p h => slices_disjoint _ 0 3104 3104 576 c.stackValid
      (by decide) (by change _ ≤ 3728; decide) (by decide) (by decide) p ⟨h.2,h.1⟩
  have leftOutput : (inputArea child).Disjoint (outputArea child) := by
    rw [input,output]
    exact fun p h => c.stackResult p ⟨scratch_inside c p h.1,h.2⟩
  refine {
    cpu := child, pc := pc, mapped := ⟨?_,?_,?_,?_⟩, placement := ?_, returnAligned := f.link
    stackAvailable := child_available c f, stackAligned := child_aligned c f
    stackRAM := by rw [multiplyStack_slice f.sp]; exact c.stackRAM.offset (k := 0) (size := 3104) (by decide) (by decide)
    input := input.symm ▸ scratch_window c
    other := by rw [other]; exact ⟨c.baseValid,c.alignedBase,c.baseRAM⟩
    output := by rw [output]; exact ⟨c.resultValid,c.alignedResult,c.resultRAM⟩
    localWindow := fun op => (lp op).symm ▸ constant_window c (.localPool op)
    localMatch := fun op => by rw [lp]; exact ctx.localMatch c op
    arithmetic := fun op => (pool op).symm ▸ constant_window c (.multiplyPool op)
    arithmeticMatch := fun op => by rw [pool]; exact ctx.modulus c false op
    arithmeticInverse := by rw [pool]; exact ctx.inverse c false
    inputOutput := leftOutput
    otherOutput := by rw [other,output]; exact fun p h => c.resultBase p ⟨h.2,h.1⟩
    inputStack := leftFrame
    otherStack := by rw [other]; exact fun p h => c.stackBase p ⟨work p h.2,h.1⟩
    outputStack := by rw [output]; exact fun p h => c.stackResult p ⟨work p h.2,h.1⟩
    separated := ?_
    readInput := fun p h => ctx.byte_read c.stackValid (by change 3728 % 8 = 0; decide)
      c.readStack p (scratch_inside c p (by rwa [input] at h))
    readOther := by rw [other]; exact ctx.byte_read c.baseValid (by change 576 % 8 = 0; decide) c.readBase
    readStack := fun p h => ctx.byte_read c.stackValid (by change 3728 % 8 = 0; decide) c.readStack p (work p h)
    writeStack := fun p h => ctx.byte_write c.stackValid (by change 3728 % 8 = 0; decide) c.writeStack p (work p h)
    readOutput := by rw [output]; exact ctx.byte_read c.resultValid (by change 576 % 8 = 0; decide) c.readResult
    writeOutput := by rw [output]; exact ctx.byte_write c.resultValid (by change 576 % 8 = 0; decide) c.writeResult
    readConstants := ?_, inputCanonical := ?_, otherCanonical := ?_ }
  · intro i; rw [multiply_image _ _ pc]; exact placed.image (.multiply i)
  · intro i; rw [multiply_image _ _ pc]; exact placed.execute (.multiply i)
  · intro i; rw [multiply_image _ _ pc]; exact placed.even (.multiply i)
  · intro rotate j fits
    rw [multiply_image _ _ pc]
    exact placed.suffix rotate j fits
  · intro i; rw [multiply_image _ _ pc]
    exact ⟨(c.placement (.multiply i)).window,placed.execute (.multiply i),(c.placement (.multiply i)).packed⟩
  · intro p ex sh
    have writing : (resultRegion c.cpu).Contains p ∨ (stack c.cpu).Contains p :=
      ex.elim (fun h => .inl (by rwa [output] at h)) (fun h => .inr (work p h))
    have away (k : Constant) (h : (constantRegion c.cpu k).Contains p) : False :=
      writing.elim (fun w => c.resultConstants k p ⟨w,h⟩) (fun w => c.stackConstants k p ⟨w,h⟩)
    rcases sh with ⟨i,h⟩|(⟨op,h⟩|⟨op,h⟩)|(h|h)
    · rw [imageEq] at h
      exact writing.elim (fun w => c.resultCode _ p ⟨w,h⟩) (fun w => c.stackCode _ p ⟨w,h⟩)
    · exact away (.multiplyPool op) (by rw [← pool]; exact h)
    · exact away (.localPool op) (by rw [← lp]; exact h)
    · exact ex.elim (fun w => leftOutput p ⟨h,w⟩) (fun w => leftFrame p ⟨h,w⟩)
    · rw [other] at h
      exact writing.elim (fun w => c.resultBase p ⟨w,h⟩) (fun w => c.stackBase p ⟨w,h⟩)
  · rintro p (⟨op,h⟩|⟨op,h⟩)
    · exact constant_read c ctx (.multiplyPool op) p (by rw [← pool]; exact h)
    · exact constant_read c ctx (.localPool op) p (by rw [← lp]; exact h)
  · intro i
    change (readFp6 child.mem (child.reg 10#5 + BitVec.ofNat 64 (288 * i.val))).canonical
    rw [src]
    exact good i
  · intro i
    change (readFp6 child.mem (child.reg 11#5 + BitVec.ofNat 64 (288 * i.val))).canonical
    rw [rhs]
    exact ctx.baseCanonical c i

end Crypto.BlsFp12CyclotomicPow.RISCV64
