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

omit [FeatureProfile] in
theorem square_canonical (m : Arm64.Memory) (p : Val) (good : BlsFp12Mul.isCanonical m p)
    (i : Fin 6) : (readFp2 m (p + BitVec.ofNat 64 (96 * i.val))).canonical := by
  have lo := good 0
  have hi := good 1
  change (readFp6 m (p + 0#64)).canonical at lo
  rw [BitVec.add_zero] at lo
  fin_cases i
  · have h := lo.1
    change (readFp2 m (p + 0#64)).canonical at h ⊢
    exact h
  · exact lo.2.1
  · exact lo.2.2
  · have h := hi.1
    change (readFp2 m (p + 288#64 + 0#64)).canonical at h
    simpa using h
  · simpa only [BlsFp6Neg.readFp6, BlsFp6Neg.gatherFp6, BlsFp6Neg.coefficientRegion,
      BlsFp6Neg.coefficientOffset, coefficientAt, BitVec.add_assoc] using hi.2.1
  · simpa only [BlsFp6Neg.readFp6, BlsFp6Neg.gatherFp6, BlsFp6Neg.coefficientRegion,
      BlsFp6Neg.coefficientOffset, coefficientAt, BitVec.add_assoc] using hi.2.2

open Crypto.BlsFp12CyclotomicSquareStandard.X86_64
  (inputArea outputArea layout frame scope incoming arithmeticPool constants read_value)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)

theorem square_pool (s child : Cpu) (pc : child.rip = (squareAnchor s).rip) (op : BlsFp2MulStandard.Operation) :
    arithmeticPool child op = constantRegion s (.squarePool op) := by
  cases op <;>
    simp only [constantRegion, arithmeticPool, BlsFp2MulStandard.X86_64.poolRegion,
      BlsFp12CyclotomicSquareStandard.X86_64.anchor, pc]

theorem square_inputs (s child : Cpu) (src : child.regs.get .rdi = (resultRegion s).base) (b : Bool) :
    inputArea child b = BlsFp12Conjugate.slice (resultRegion s) (if b then 288 else 0) 288 := by
  cases b
  · change (⟨child.regs.get .rdi,288⟩ : Region) = ⟨(resultRegion s).base+0#64,288⟩
    rw [src, BitVec.add_zero]
  · change (⟨child.regs.get .rdi+288#64,288⟩ : Region) = _
    rw [src]
    rfl

set_option maxHeartbeats 1500000 in
noncomputable def square_invocation {base : Val} (c : Invocation base) (child : Cpu)
    (pc : child.rip = (squareAnchor c.cpu).rip) (f : ChildContext c.cpu child)
    (ctx : Context c.cpu child) (src : child.regs.get .rdi = (resultRegion c.cpu).base)
    (dst : child.regs.get .rsi = (scratch c.cpu).base)
    (good : BlsFp12Mul.isCanonical (byteView child.mem) (resultRegion c.cpu).base) :
    BlsFp12CyclotomicSquareStandard.X86_64.Invocation (squareAnchor c.cpu).rip := by
  have output : outputArea child = scratch c.cpu := by
    change (⟨child.regs.get .rsi,576⟩ : Region) = _
    rw [dst]
    rfl
  have incomingEq : incoming child = callLink c.cpu := by
    change (⟨child.regs.get .rsp,8⟩ : Region) = _
    rw [f.sp]
    rfl
  have inputs (b : Bool) (p : Val) (h : (inputArea child b).Contains p) : (resultRegion c.cpu).Contains p := by
    rw [square_inputs _ _ src] at h
    exact slice_inside _ (if b then 288 else 0) 288 c.resultValid
      (by cases b <;> change _ ≤ 576 <;> decide) (by decide) p h
  have out (p : Val) (h : (outputArea child).Contains p) : (stack c.cpu).Contains p := by
    rw [output] at h
    exact scratch_inside c p h
  have work := sqStackInside c f
  have imageEq (i : BlsFp12CyclotomicSquareStandard.X86_64.Image) :
      i.region child = text c.cpu (.square i) := by
    change (⟨i.address child, _⟩ : Region) = _
    rw [square_image_address _ _ pc]
    rfl
  have placed := ctx.placed c
  have pool := square_pool _ _ pc
  have stackLink : (frame child).Disjoint (incoming child) := by
    rw [incomingEq,square_stack_slice f.sp]
    exact slices_disjoint _ 1216 1704 2920 8 c.stackValid
      (by decide) (by change _ ≤ 3560; decide) (by decide) (by decide)
  have outLink : (outputArea child).Disjoint (incoming child) := by
    rw [output,incomingEq]
    exact fun p h => slices_disjoint _ 2920 8 2928 576 c.stackValid
      (by decide) (by change _ ≤ 3560; decide) (by decide) (by decide) p ⟨h.2,h.1⟩
  refine {
    cpu := child, authority := restrict c.authority (scope child), pc := pc, live := f.live
    codeLoaded := ?_, codeRights := ?_, codeValid := fun i => (imageEq i).symm ▸ c.codeValid (.square i)
    permissions := restricted _ _, wx := fun p hx hw => c.wx p hx.1 hw.1
    stackAvailable := Nat.le_trans (by change 1704 ≤ 2920; decide) (child_available c f)
    stackAligned := child_stack_aligned c f, inputAligned := ?_, outputAligned := ?_
    inputValid := ?_, outputValid := output.symm ▸ scratch_valid c, incomingValid := incomingEq.symm ▸ linkSliceValid c
    arithmeticValid := fun op => (pool op).symm ▸ c.constantsValid (.squarePool op)
    arithmeticMatch := fun op => by rw [pool]; exact ctx.modulus c true op
    arithmeticInverse := by rw [pool]; exact ctx.inverse c true
    inputOutput := fun b p h => c.stackResult p ⟨out p h.2, inputs b p h.1⟩
    inputStack := fun b p h => c.stackResult p ⟨work p h.2, inputs b p h.1⟩
    outputStack := ?_, separated := ?_, canonicalTarget := c.squareTargets, canonicalLink := c.squareLinks
    returnCanonical := by rw [incomingEq]; exact f.ret
    readInput := fun b => read_restricted (fun p h => c.readResult p (inputs b p h))
      (fun p h => .inl (.inr (.inr (.inr ⟨b,h⟩))))
    readStack := read_restricted (fun p h => c.readStack p (work p h)) (fun _ h => .inr (.inr h))
    writeStack := write_restricted (fun p h => c.writeStack p (work p h)) (fun _ h => .inr h)
    readOutput := read_restricted (fun p h => c.readStack p (out p h)) (fun _ h => .inr (.inl h))
    writeOutput := write_restricted (fun p h => c.writeStack p (out p h)) (fun _ h => .inl h)
    readIncoming := read_restricted (fun p h => c.readStack p (linkInside c p (by rwa [incomingEq] at h)))
      (fun _ h => .inl (.inr (.inr (.inl h))))
    readConstants := ?_, reduced := ?_ }
  · intro i
    rw [square_image_address _ _ pc]
    exact placed.image (.square i)
  · intro i
    apply code_restricted
    · rw [square_image_address _ _ pc]
      exact placed.execute (.square i)
    · change (i.region child).Valid
      rw [imageEq i]
      exact c.codeValid (.square i)
    · exact fun p h => .inl (.inl ⟨i,h⟩)
  · intro b
    change (if b then child.regs.get .rdi + 288#64 else child.regs.get .rdi).toNat % 8 = 0
    rw [src]
    split
    · rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,c.resultAligned]
      decide
    · exact c.resultAligned
  · change (child.regs.get .rsi).toNat % 8 = 0
    rw [dst]
    exact scratch_aligned c
  · intro b
    rw [square_inputs _ _ src]
    exact slice_valid _ _ _ c.resultValid (by cases b <;> change _ ≤ 576 <;> decide) (by decide)
  · rw [output,square_stack_slice f.sp]
    exact fun p h => slices_disjoint _ 1216 1704 2928 576 c.stackValid
      (by decide) (by change _ ≤ 3560; decide) (by decide) (by decide) p ⟨h.2,h.1⟩
  · intro p ex sh
    have st := ex.elim (out p) (work p)
    rcases sh with ⟨i,h⟩|⟨op,h⟩|h|⟨b,h⟩
    · rw [imageEq] at h
      exact c.stackCode _ p ⟨st,h⟩
    · rw [pool] at h
      exact c.stackConstants _ p ⟨st,h⟩
    · exact ex.elim (fun x => outLink p ⟨x,h⟩) (fun x => stackLink p ⟨x,h⟩)
    · exact c.stackResult p ⟨st,inputs b p h⟩
  · intro p h
    obtain ⟨op,r⟩ := h
    have cp := c.readConstants (.squarePool op) p (by rwa [← pool])
    exact ⟨cp.1,cp.2,.inl (.inr (.inl ⟨op,r⟩))⟩
  · rintro ⟨b,i⟩
    rw [← read_value]
    change (readFp2 (byteView child.mem)
      ((if b then child.regs.get .rdi + 288#64 else child.regs.get .rdi) +
       BitVec.ofNat 64 (96 * i.val))).canonical
    rw [src]
    cases b <;> fin_cases i <;>
      simp only [Bool.false_eq_true,if_false,if_true,BitVec.add_assoc]
    · exact square_canonical (byteView child.mem) (resultRegion c.cpu).base good 0
    · exact square_canonical (byteView child.mem) (resultRegion c.cpu).base good 1
    · exact square_canonical (byteView child.mem) (resultRegion c.cpu).base good 2
    · exact square_canonical (byteView child.mem) (resultRegion c.cpu).base good 3
    · exact square_canonical (byteView child.mem) (resultRegion c.cpu).base good 4
    · exact square_canonical (byteView child.mem) (resultRegion c.cpu).base good 5
end Crypto.BlsFp12CyclotomicPow.X86_64
