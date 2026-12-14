import Proofs.BlsFp12CyclotomicPow.X86Context
import Proofs.BlsFp12CyclotomicPow.X86ChildContext

set_option autoImplicit false
set_option maxRecDepth 14000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFp6Mul.X86_64 (restrict restricted)
open Crypto.BlsFp12Conjugate (slices_disjoint)
open Crypto.BlsFp6Neg (readFp2 readFp6)
open Crypto.BlsFp12Mul (coefficientAt)

open Crypto.BlsFp12MulStandard.X86_64
  (inputArea otherArea outputArea layout frame scope incoming arithmeticPool constants localPool)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)

theorem multiply_pool (s child : Cpu) (pc : child.rip = (multiplyAnchor s).rip) (op : BlsFp2MulStandard.Operation) :
    arithmeticPool child op = constantRegion s (.multiplyPool op) := by
  cases op <;>
    simp only [constantRegion, arithmeticPool, BlsFp12MulStandard.X86_64.product,
      BlsFp6MulStandard.X86_64.arithmeticPool, BlsFp2MulStandard.X86_64.poolRegion,
      BlsFp12MulStandard.X86_64.anchor, BlsFp6MulStandard.X86_64.anchor, pc]

theorem local_pool (s child : Cpu) (pc : child.rip = (multiplyAnchor s).rip)
    (op : BlsFp12MulStandard.X86_64.LocalPool) :
    localPool child op = constantRegion s (.localPool op) := by
  cases op <;> simp only [constantRegion, localPool, BlsFp6MulVStandard.X86_64.modulusPool,
    BlsFp12MulStandard.X86_64.anchor, pc]

set_option maxHeartbeats 1500000 in
noncomputable def multiply_invocation {base : Val} (c : Invocation base) (child : Cpu)
    (pc : child.rip = (multiplyAnchor c.cpu).rip) (f : ChildContext c.cpu child)
    (ctx : Context c.cpu child) (src : child.regs.get .rdi = (scratch c.cpu).base)
    (rhs : child.regs.get .rsi = (baseRegion c.cpu).base)
    (dst : child.regs.get .rdx = (resultRegion c.cpu).base)
    (good : BlsFp12Mul.isCanonical (byteView child.mem) (scratch c.cpu).base) :
    BlsFp12MulStandard.X86_64.Invocation (multiplyAnchor c.cpu).rip := by
  have output : outputArea child = resultRegion c.cpu := by
    change (⟨child.regs.get .rdx,576⟩ : Region) = _
    rw [dst]
    rfl
  have input : inputArea child = scratch c.cpu := by
    change (⟨child.regs.get .rdi,576⟩ : Region) = _
    rw [src]
    rfl
  have other : otherArea child = baseRegion c.cpu := by
    change (⟨child.regs.get .rsi,576⟩ : Region) = _
    rw [rhs]
    rfl
  have incomingEq : incoming child = callLink c.cpu := by
    change (⟨child.regs.get .rsp,8⟩ : Region) = _
    rw [f.sp]
    rfl
  have work := mulStackInside c f
  have imageEq (i : BlsFp12MulStandard.X86_64.Image) :
      i.region child = text c.cpu (.multiply i) := by
    change (⟨i.address child, _⟩ : Region) = _
    rw [multiply_image_address _ _ pc]
    rfl
  have placed := ctx.placed c
  have pool := multiply_pool _ _ pc
  have lp := local_pool _ _ pc
  have stackLink : (frame child).Disjoint (incoming child) := by
    rw [incomingEq,multiply_stack_slice f.sp]
    exact slices_disjoint _ 0 2920 2920 8 c.stackValid
      (by decide) (by change _ ≤ 3560; decide) (by decide) (by decide)
  have leftFrame : (inputArea child).Disjoint (frame child) := by
    rw [input,multiply_stack_slice f.sp]
    exact fun p h => slices_disjoint _ 0 2920 2928 576 c.stackValid
      (by decide) (by change _ ≤ 3560; decide) (by decide) (by decide) p ⟨h.2,h.1⟩
  have leftOutput : (inputArea child).Disjoint (outputArea child) := by
    rw [input,output]
    exact fun p h => c.stackResult p ⟨scratch_inside c p h.1,h.2⟩
  refine {
    cpu := child, authority := restrict c.authority (scope child), pc := pc, live := f.live
    codeLoaded := ?_, codeRights := ?_, codeValid := fun i => (imageEq i).symm ▸ c.codeValid (.multiply i)
    permissions := restricted _ _, wx := fun p hx hw => c.wx p hx.1 hw.1
    stackAvailable := child_available c f, stackAligned := child_stack_aligned c f
    inputAligned := by change (child.regs.get .rdi).toNat % 8 = 0; rw [src]; exact scratch_aligned c
    otherAligned := by change (child.regs.get .rsi).toNat % 8 = 0; rw [rhs]; exact c.baseAligned
    outputAligned := by change (child.regs.get .rdx).toNat % 8 = 0; rw [dst]; exact c.resultAligned
    inputValid := input.symm ▸ scratch_valid c, otherValid := other.symm ▸ c.baseValid
    outputValid := output.symm ▸ c.resultValid, incomingValid := incomingEq.symm ▸ linkSliceValid c
    localExtent := fun op => (lp op).symm ▸ c.constantsValid (.localPool op)
    localAligned := fun op => by rw [lp]; exact c.localAligned op
    localMatch := fun op => by rw [lp]; exact ctx.localMatch c op
    arithmeticValid := fun op => (pool op).symm ▸ c.constantsValid (.multiplyPool op)
    arithmeticMatch := fun op => by rw [pool]; exact ctx.modulus c false op
    arithmeticInverse := by rw [pool]; exact ctx.inverse c false
    inputOutput := leftOutput
    otherOutput := by rw [other,output]; exact fun p h => c.resultBase p ⟨h.2,h.1⟩
    inputStack := leftFrame
    otherStack := by rw [other]; exact fun p h => c.stackBase p ⟨work p h.2,h.1⟩
    outputStack := by rw [output]; exact fun p h => c.stackResult p ⟨work p h.2,h.1⟩
    separated := ?_, canonicalTarget := c.multiplyTargets, canonicalLink := c.multiplyLinks
    returnCanonical := by rw [incomingEq]; exact f.ret
    readInput := read_restricted (fun p h => c.readStack p (scratch_inside c p (by rwa [input] at h)))
      (fun _ h => .inl (.inr (.inr (.inr (.inl h)))))
    readOther := read_restricted (by rw [other]; exact c.readBase) (fun _ h => .inl (.inr (.inr (.inr (.inr h)))))
    readStack := read_restricted (fun p h => c.readStack p (work p h)) (fun _ h => .inr (.inr h))
    writeStack := write_restricted (fun p h => c.writeStack p (work p h)) (fun _ h => .inr h)
    readOutput := read_restricted (by rw [output]; exact c.readResult) (fun _ h => .inr (.inl h))
    writeOutput := write_restricted (by rw [output]; exact c.writeResult) (fun _ h => .inl h)
    readIncoming := read_restricted (fun p h => c.readStack p (linkInside c p (by rwa [incomingEq] at h)))
      (fun _ h => .inl (.inr (.inr (.inl h))))
    readConstants := ?_, canonicalInput := ?_, canonicalOther := ?_ }
  · intro i
    rw [multiply_image_address _ _ pc]
    exact placed.image (.multiply i)
  · intro i
    apply code_restricted
    · rw [multiply_image_address _ _ pc]
      exact placed.execute (.multiply i)
    · change (i.region child).Valid
      rw [imageEq i]
      exact c.codeValid (.multiply i)
    · exact fun p h => .inl (.inl ⟨i,h⟩)
  · intro p ex sh
    have writing : (resultRegion c.cpu).Contains p ∨ (stack c.cpu).Contains p :=
      ex.elim (fun h => .inl (by rwa [output] at h)) (fun h => .inr (work p h))
    have away (k : Constant) (h : (constantRegion c.cpu k).Contains p) : False :=
      writing.elim (fun w => c.resultConstants k p ⟨w,h⟩) (fun w => c.stackConstants k p ⟨w,h⟩)
    rcases sh with ⟨i,h⟩|(⟨op,h⟩|⟨op,h⟩)|h|(h|h)
    · rw [imageEq] at h
      exact writing.elim (fun w => c.resultCode _ p ⟨w,h⟩) (fun w => c.stackCode _ p ⟨w,h⟩)
    · exact away (.multiplyPool op) (by rw [← pool]; exact h)
    · exact away (.localPool op) (by rw [← lp]; exact h)
    · exact ex.elim (fun w => c.stackResult p ⟨linkInside c p (by rwa [incomingEq] at h),by rwa [output] at w⟩)
        (fun w => stackLink p ⟨w,h⟩)
    · exact ex.elim (fun w => leftOutput p ⟨h,w⟩) (fun w => leftFrame p ⟨h,w⟩)
    · rw [other] at h
      exact writing.elim (fun w => c.resultBase p ⟨w,h⟩) (fun w => c.stackBase p ⟨w,h⟩)
  · intro p h
    have ok : canonical p = true ∧ c.authority.readable p := by
      rcases h with ⟨op,r⟩|⟨op,r⟩
      · apply c.readConstants (.multiplyPool op)
        rw [← pool]; exact r
      · apply c.readConstants (.localPool op)
        rw [← lp]; exact r
    exact ⟨ok.1,ok.2,.inl (.inr (.inl h))⟩
  · intro i
    change (readFp6 (byteView child.mem) (child.regs.get .rdi + BitVec.ofNat 64 (288 * i.val))).canonical
    rw [src]
    exact good i
  · intro i
    change (readFp6 (byteView child.mem) (child.regs.get .rsi + BitVec.ofNat 64 (288 * i.val))).canonical
    rw [rhs]
    exact ctx.baseCanonical c i

end Crypto.BlsFp12CyclotomicPow.X86_64
