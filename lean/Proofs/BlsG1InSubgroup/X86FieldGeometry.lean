import Proofs.BlsG1InSubgroup.X86Scope

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

set_option maxRecDepth 16000

def FieldAddress.region (address : FieldAddress) (base : Val) (s : Cpu) : Region :=
  ⟨address.value base s,48⟩

def FieldAddress.fixedWindow (addr : FieldAddress) : Prop :=
  match addr with
  | .stack off _ => off.toNat + 48 ≤ 392
  | .point off => off.toNat + 48 ≤ 144
  | .beta => True

theorem field_windows (site : Fin 10) :
    (fieldOperands site).1.fixedWindow ∧ (fieldOperands site).2.1.fixedWindow ∧
    (fieldOperands site).2.2.fixedWindow := by
  fin_cases site <;> simp [fieldOperands, FieldAddress.fixedWindow]

theorem FieldAddress.stack_slice (off : Val) (len : Nat) (base : Val) {initial s : Cpu}
    (stack : s.regs.get .rsp = initial.regs.get .rsp - 392#64) :
    (FieldAddress.stack off len).region base s = slice (fullStack initial) (1888 + off.toNat) 48 := by
  unfold FieldAddress.region FieldAddress.value fullStack slice
  rw [stack, BitVec.ofNat_add, BitVec.ofNat_toNat]
  congr 1
  bv_omega

theorem FieldAddress.point_slice (off : Val) (base : Val) {initial s : Cpu}
    (input : s.regs.get .rbx = initial.regs.get .rdi) :
    (FieldAddress.point off).region base s = slice (inputRegion initial) off.toNat 48 := by
  unfold FieldAddress.region FieldAddress.value slice inputRegion Crypto.BlsG1Double.pointRegion
  rw [input, BitVec.ofNat_toNat]
  simp

theorem FieldAddress.window_resources {adx : Bool} {base : Val} (c : Invocation adx base)
    {s : Cpu} (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 392#64)
    (input : s.regs.get .rbx = c.cpu.regs.get .rdi) (beta : (betaRegion base).Valid)
    (address : FieldAddress) (fits : address.fixedWindow) :
    (address.region base s).Valid ∧
    (∀ p, (address.region base s).Contains p → canonical p = true ∧ c.clipped.readable p) ∧
    (slice (fullStack c.cpu) 1824 64).Disjoint (address.region base s) := by
  cases address with
  | stack off len =>
    rw [FieldAddress.stack_slice off len base stack]
    have room : 1888 + off.toNat + 48 ≤ (fullStack c.cpu).bytes := by
      change off.toNat + 48 ≤ 392 at fits
      change _ ≤ 2288
      omega
    have ownedRoom : 1888 + off.toNat + 48 ≤ (ownedStack c.cpu).bytes := by
      change off.toNat + 48 ≤ 392 at fits
      change _ ≤ 2280
      omega
    refine ⟨slice_valid _ _ _ c.stackValid room (by decide), ?_,
      slices_disjoint _ _ _ _ _ c.stackValid (by omega) room (by decide) (by decide)⟩
    intro p hit
    have valid : (ownedStack c.cpu).Valid :=
      slice_valid _ _ _ c.stackValid (by change 2280 ≤ 2288; decide) (by decide)
    have eq : slice (ownedStack c.cpu) (1888+off.toNat) 48 = slice (fullStack c.cpu) (1888+off.toNat) 48 := by
      simp only [ownedStack, slice, BitVec.add_zero]
    exact c.stack_read p (slice_inside _ _ _ valid ownedRoom (by decide) p (eq.symm ▸ hit))
  | point off =>
    rw [FieldAddress.point_slice off base input]
    have room : off.toNat + 48 ≤ (inputRegion c.cpu).bytes := fits
    refine ⟨slice_valid _ _ _ c.inputValid room (by decide), ?_, ?_⟩
    · intro p hit
      exact c.input_read p (slice_inside _ _ _ c.inputValid room (by decide) p hit)
    · intro p both
      exact c.inputStack p ⟨slice_inside _ _ _ c.inputValid room (by decide) p both.2,
        slice_inside _ _ _ c.stackValid (by change 1824+64 ≤ 2288; decide) (by decide) p both.1⟩
  | beta =>
    change (betaRegion base).Valid ∧
      (∀ p, (betaRegion base).Contains p → canonical p = true ∧ c.clipped.readable p) ∧
      (slice (fullStack c.cpu) 1824 64).Disjoint (betaRegion base)
    refine ⟨beta, fun p h => c.literal_read p (.inr (.inl h)), ?_⟩
    intro p both
    have valid : (ownedStack c.cpu).Valid :=
      slice_valid _ _ _ c.stackValid (by change 2280 ≤ 2288; decide) (by decide)
    have eq : slice (ownedStack c.cpu) 1824 64 = slice (fullStack c.cpu) 1824 64 := by
      simp only [ownedStack, slice, BitVec.add_zero]
    exact c.immutable p (.inr (.inr (.inl both.2))) (.inr
      (slice_inside _ _ _ valid (by change 1824+64 ≤ 2280; decide) (by decide) p (eq.symm ▸ both.1)))

def outputOffset (site : Fin 10) : Nat := [144,192,240,288,240,240,144,192,240,144][site.val]!

theorem field_output_slice (site : Fin 10) {base : Val} {initial s : Cpu}
    (stack : s.regs.get .rsp = initial.regs.get .rsp - 392#64) :
    (fieldOperands site).2.2.region base s = slice (ownedStack initial) (1888+outputOffset site) 48 := by
  have eq (j : Nat) : slice (fullStack initial) j 48 = slice (ownedStack initial) j 48 := by
    simp only [ownedStack,slice,BitVec.add_zero]
  rw [← eq]
  fin_cases site <;> exact FieldAddress.stack_slice _ _ _ stack

theorem field_output_write {adx : Bool} {base : Val} (c : Invocation adx base) {s : Cpu} (site : Fin 10)
    (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 392#64) :
    ∀ p, ((fieldOperands site).2.2.region base s).Contains p → canonical p = true ∧ c.clipped.writable p := by
  rw [field_output_slice site stack]
  have valid : (ownedStack c.cpu).Valid :=
    slice_valid _ _ _ c.stackValid (by change 2280 ≤ 2288; decide) (by decide)
  have fits : ∀ i : Fin 10, 1888 + outputOffset i + 48 ≤ 2280 := by decide +kernel
  intro p hit
  exact c.stack_write p (slice_inside _ _ _ valid (fits site) (by decide) p hit)

theorem field_output_inside {base : Val} {initial s : Cpu} (site : Fin 10)
    (valid : (fullStack initial).Valid) (stack : s.regs.get .rsp = initial.regs.get .rsp - 392#64)
    (p : Val) (present : ((fieldOperands site).2.2.region base s).Contains p) : (ownedStack initial).Contains p := by
  rw [field_output_slice site stack] at present
  have ownedValid : (ownedStack initial).Valid :=
    slice_valid _ _ _ valid (by change 2280 ≤ 2288; decide) (by decide)
  have fits : ∀ i : Fin 10, 1888 + outputOffset i + 48 ≤ 2280 := by decide +kernel
  exact slice_inside _ _ _ ownedValid (fits site) (by decide) p present

def FieldAddress.separateOutput (address : FieldAddress) (output : Nat) : Prop :=
  match address with
  | .stack off _ => off.toNat + 48 ≤ output ∨ output + 48 ≤ off.toNat
  | _ => True

theorem field_output_separate (site : Fin 10) :
    (fieldOperands site).1.separateOutput (outputOffset site) ∧
    (fieldOperands site).2.1.separateOutput (outputOffset site) := by
  fin_cases site <;> simp [fieldOperands, outputOffset, FieldAddress.separateOutput]

theorem field_operand_apart {adx : Bool} {base : Val} (c : Invocation adx base) {s : Cpu}
    (site : Fin 10) (address : FieldAddress) (fits : address.fixedWindow)
    (separate : address.separateOutput (outputOffset site))
    (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 392#64)
    (input : s.regs.get .rbx = c.cpu.regs.get .rdi) :
    ((fieldOperands site).2.2.region base s).Disjoint (address.region base s) := by
  have ownedInside (p : Val) (h : (ownedStack c.cpu).Contains p) : (fullStack c.cpu).Contains p :=
    slice_inside _ _ _ c.stackValid (by change 2280 ≤ 2288; decide) (by decide) p h
  cases address with
  | stack off len =>
    rw [field_output_slice site stack, FieldAddress.stack_slice off len base stack]
    have eq (j : Nat) : slice (ownedStack c.cpu) j 48 = slice (fullStack c.cpu) j 48 := by
      simp only [ownedStack,slice,BitVec.add_zero]
    rw [eq]
    have limit : ∀ i : Fin 10, 1888 + outputOffset i + 48 ≤ 2288 := by decide +kernel
    change off.toNat + 48 ≤ 392 at fits
    change off.toNat + 48 ≤ outputOffset site ∨ outputOffset site + 48 ≤ off.toNat at separate
    rcases separate with earlier | later
    · intro p both
      exact slices_disjoint _ _ _ _ _ c.stackValid (by omega) (limit site) (by decide) (by decide) p ⟨both.2,both.1⟩
    · exact slices_disjoint _ _ _ _ _ c.stackValid (by omega) (by change _ ≤ 2288; omega) (by decide) (by decide)
  | point off =>
    rw [FieldAddress.point_slice off base input]
    intro p both
    exact c.inputStack p ⟨slice_inside _ _ _ c.inputValid fits (by decide) p both.2,
      ownedInside p (field_output_inside site c.stackValid stack p both.1)⟩
  | beta =>
    intro p both
    exact c.immutable p (.inr (.inr (.inl both.2))) (.inr
      (field_output_inside site c.stackValid stack p both.1))

#print axioms FieldAddress.window_resources
#print axioms field_output_write

end Crypto.BlsG1InSubgroup.X86_64
