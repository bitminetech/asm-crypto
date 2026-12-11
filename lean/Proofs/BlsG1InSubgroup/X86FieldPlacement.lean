import Proofs.BlsG1InSubgroup.X86FieldGeometry

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpMul.X86_64 (DataPermitted)

set_option maxRecDepth 16000

def leftField (s : Cpu) : Region := ⟨s.regs.get .rdi,48⟩
def rightField (s : Cpu) : Region := ⟨s.regs.get .rsi,48⟩
def outField (s : Cpu) : Region := ⟨s.regs.get .rdx,48⟩
def fieldSpill (s : Cpu) : Region := ⟨s.regs.get .rsp - 56#64,64⟩
def fieldLink (s : Cpu) : Region := ⟨s.regs.get .rsp,8⟩

structure FieldPlacement (a : Authority) (s : Cpu) : Prop where
  leftValid : (leftField s).Valid
  rightValid : (rightField s).Valid
  outputValid : (outField s).Valid
  spillValid : (fieldSpill s).Valid
  linkValid : (fieldLink s).Valid
  leftApart : (fieldSpill s).Disjoint (leftField s)
  rightApart : (fieldSpill s).Disjoint (rightField s)
  outputApart : (fieldSpill s).Disjoint (outField s)
  outputLeft : (outField s).Disjoint (leftField s)
  outputRight : (outField s).Disjoint (rightField s)
  leftRead : ∀ p, (leftField s).Contains p → canonical p = true ∧ a.readable p
  rightRead : ∀ p, (rightField s).Contains p → canonical p = true ∧ a.readable p
  outputRead : ∀ p, (outField s).Contains p → canonical p = true ∧ a.readable p
  outputWrite : ∀ p, (outField s).Contains p → canonical p = true ∧ a.writable p
  spillRead : ∀ p, (fieldSpill s).Contains p → canonical p = true ∧ a.readable p
  spillWrite : ∀ p, (fieldSpill s).Contains p → canonical p = true ∧ a.writable p
  linkRead : ∀ p, (fieldLink s).Contains p → canonical p = true ∧ a.readable p
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

private theorem nested_slice {s : Cpu} (off bytes : Nat) :
    slice (ownedStack s) off bytes = slice (fullStack s) off bytes := by
  simp only [ownedStack, slice, BitVec.add_zero]

theorem field_placement {adx : Bool} {base : Val} (c : Invocation adx base)
    {site : Fin 10} {s child : Cpu} (entry : FieldEntry adx site base s child)
    (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 392#64)
    (point : s.regs.get .rbx = c.cpu.regs.get .rdi) (beta : (betaRegion base).Valid) :
    FieldPlacement c.clipped child := by
  have left : leftField child = (fieldOperands site).1.region base s := by
    simp [leftField, FieldAddress.region, entry.left]
  have right : rightField child = (fieldOperands site).2.1.region base s := by
    simp [rightField, FieldAddress.region, entry.right]
  have output : outField child = (fieldOperands site).2.2.region base s := by
    simp [outField, FieldAddress.region, entry.result]
  have spill : fieldSpill child = slice (fullStack c.cpu) 1824 64 := (field_stack stack entry).1
  have link : fieldLink child = nestedLink c.cpu := by
    rw [fieldLink, entry.stack, nested_link_base stack]
    rfl
  have insideSpill (p : Val) (h : (fieldSpill child).Contains p) :
      (ownedStack c.cpu).Contains p := by
    rw [spill, ← nested_slice] at h
    have valid : (ownedStack c.cpu).Valid :=
      slice_valid _ _ _ c.stackValid (by change 2280 ≤ 2288; decide) (by decide)
    exact slice_inside _ _ _ valid (by change 1824+64 ≤ 2280; decide) (by decide) p h
  have linkIn (p : Val) (h : (fieldLink child).Contains p) : (fieldSpill child).Contains p := by
    rw [link, spill] at *
    have eq : nestedLink c.cpu = slice (slice (fullStack c.cpu) 1824 64) 56 8 := by
      simp only [nestedLink, slice, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact slice_inside _ _ _ (slice_valid _ _ _ c.stackValid (by change 1824+64 ≤ 2288; decide) (by decide))
      (by change 56+8 ≤ 64; decide) (by decide) p (eq ▸ h)
  obtain ⟨lvalid,lread,lsep⟩ := FieldAddress.window_resources c stack point beta _ (field_windows site).1
  obtain ⟨rvalid,rread,rsep⟩ := FieldAddress.window_resources c stack point beta _ (field_windows site).2.1
  obtain ⟨ovalid,oread,osep⟩ := FieldAddress.window_resources c stack point beta _ (field_windows site).2.2
  refine ⟨left.symm ▸ lvalid,right.symm ▸ rvalid,output.symm ▸ ovalid,
    spill.symm ▸ slice_valid _ _ _ c.stackValid (by change 1824+64 ≤ 2288; decide) (by decide),
    link.symm ▸ slice_valid _ _ _ c.stackValid (by change 1880+8 ≤ 2288; decide) (by decide),
    spill.symm ▸ left.symm ▸ lsep, spill.symm ▸ right.symm ▸ rsep, spill.symm ▸ output.symm ▸ osep,
    output.symm ▸ left.symm ▸ field_operand_apart c site _ (field_windows site).1 (field_output_separate site).1 stack point,
    output.symm ▸ right.symm ▸ field_operand_apart c site _ (field_windows site).2.1 (field_output_separate site).2 stack point,
    left.symm ▸ lread,right.symm ▸ rread,output.symm ▸ oread,
    output.symm ▸ field_output_write c site stack,
    fun p h => c.stack_read p (insideSpill p h),fun p h => c.stack_write p (insideSpill p h),
    fun p h => c.stack_read p (insideSpill p (linkIn p h)),?_⟩
  have fit : ∀ adx : Bool, ∀ site : Fin 10,
      callOffset adx (fieldCallSite site) + 5 < byteLength (wrapperBytes adx) := by decide +kernel
  rw [entry.link, BitVec.add_assoc, ← show BitVec.ofNat 64 5 = 5#64 from rfl, ← BitVec.ofNat_add]
  exact ((c.code_rights .wrapper).code _ (fit adx site)).1

theorem window_permitted {a : Authority} {p : Val} {size : Nat} (write : Bool)
    (granted : ∀ j < size, canonical (p + BitVec.ofNat 64 j) = true ∧
      (if write then a.writable else a.readable) (p + BitVec.ofNat 64 j))
    (off width : Nat) (fits : off + width ≤ size) :
    DataPermitted a ⟨write, p + BitVec.ofNat 64 off, width⟩ := by
  rintro _ ⟨j, hj, rfl⟩
  change j < width at hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  cases write <;> exact granted (off + j) (by omega)

#print axioms field_placement
#print axioms window_permitted

end Crypto.BlsG1InSubgroup.X86_64
