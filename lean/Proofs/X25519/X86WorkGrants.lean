import Proofs.X25519.X86MultiplyCall
import Proofs.X25519.X86SwapCall
import Proofs.HMACSHA256.RegionSlice
import Proofs.X25519.ARM64SwapResources

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (DataByte)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted LeafGrants)
open Crypto.X25519.Mul.Standard.X86_64 (stackBase)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint stackRegion_valid)

def callStackArea (sp : Val) : Region := ⟨sp - 80#64, 592⟩

structure StackGrants (authority : Authority) (sp : Val) : Prop where
  floor : 80 ≤ sp.toNat
  localValid : (⟨sp, 512⟩ : Region).Valid
  both : ∀ p, (callStackArea sp).Contains p → canonical p = true ∧ authority.readable p ∧ authority.writable p

theorem StackGrants.valid {authority : Authority} {sp : Val} (g : StackGrants authority sp) :
    (callStackArea sp).Valid := by
  unfold Region.Valid callStackArea
  change (sp - 80#64).toNat + 592 ≤ 2 ^ 64
  have frame := Crypto.HMACSHA256.frame_base_end sp 80 g.floor
  have localFit : sp.toNat + 512 ≤ 2 ^ 64 := g.localValid
  change (sp - 80#64).toNat + 80 = sp.toNat at frame
  omega

private theorem StackGrants.rights {authority : Authority} {sp : Val} (g : StackGrants authority sp)
    (start : Nat) (fit : start < 592) :
    canonical ((sp - 80#64) + BitVec.ofNat 64 start) = true ∧
      authority.readable ((sp - 80#64) + BitVec.ofNat 64 start) ∧
      authority.writable ((sp - 80#64) + BitVec.ofNat 64 start) :=
  g.both _ (caller_region_contains_offset _ g.valid start fit)

private theorem stack_delta (sp : Val) (off : Nat) :
    sp + BitVec.ofNat 64 off = sp - 80#64 + BitVec.ofNat 64 (80 + off) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact (congrArg (· + BitVec.ofNat 64 off) (BitVec.sub_add_cancel sp 80#64)).symm

private theorem link_delta (sp : Val) :
    sp - 8#64 = sp - 80#64 + BitVec.ofNat 64 72 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem StackGrants.field_byte {authority : Authority} {sp : Val} (g : StackGrants authority sp)
    (slot : Slot) (j : Nat) (inside : j < 32) :
    canonical (sp + BitVec.ofNat 64 slot.offset + BitVec.ofNat 64 j) = true ∧
      authority.readable (sp + BitVec.ofNat 64 slot.offset + BitVec.ofNat 64 j) ∧
      authority.writable (sp + BitVec.ofNat 64 slot.offset + BitVec.ofNat 64 j) := by
  have offset : slot.offset ≤ 480 := by cases slot <;> decide
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, stack_delta]
  exact g.rights _ (by omega)

theorem StackGrants.link_byte {authority : Authority} {sp : Val} (g : StackGrants authority sp)
    (j : Nat) (inside : j < 8) :
    canonical (sp - 8#64 + BitVec.ofNat 64 j) = true ∧
      authority.readable (sp - 8#64 + BitVec.ofNat 64 j) ∧
      authority.writable (sp - 8#64 + BitVec.ofNat 64 j) := by
  rw [link_delta, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact g.rights _ (by omega)

private theorem span_contained {authority : Authority} {sp : Val} (g : StackGrants authority sp)
    (disp bytes : Nat) (fits : disp + bytes ≤ 592) (write : Bool) :
    DataPermitted authority ⟨write, sp - 80#64 + BitVec.ofNat 64 disp, bytes⟩ := by
  rintro _ ⟨k, inside, rfl⟩
  change k < bytes at inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have auth := g.rights _ (by omega : disp + k < 592)
  exact ⟨auth.1, by cases write <;> simp [auth.2.1, auth.2.2]⟩

theorem StackGrants.multiply {base : Val} {i : Fin 24} {s : Cpu} {dst a b : Slot} {authority : Authority}
    (g : StackGrants authority (s.regs.get .rsp)) (effect : CallEffect base i s)
    (plan : argumentsAt i = workArguments (.mul dst a b)) :
    Crypto.X25519.Mul.Standard.X86_64.Grants authority (called i s) := by
  have dest : (called i s).regs.get .rdx = s.regs.get .rsp + BitVec.ofNat 64 dst.offset := effect.pointers 2 dst (by rw [plan]; rfl)
  have left : (called i s).regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 a.offset := effect.pointers 0 a (by rw [plan]; rfl)
  have right : (called i s).regs.get .rsi = s.regs.get .rsp + BitVec.ofNat 64 b.offset := effect.pointers 1 b (by rw [plan]; rfl)
  have fit (slot : Slot) : slot.offset ≤ 480 := by cases slot <;> decide
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [right, BitVec.add_assoc, ← BitVec.ofNat_add, stack_delta]
    exact span_contained g _ _ (by have := fit b; have := j.isLt; omega) false
  · intro j
    rw [left, BitVec.add_assoc, ← BitVec.ofNat_add, stack_delta]
    exact span_contained g _ _ (by have := fit a; have := j.isLt; omega) false
  · intro j
    unfold stackBase
    rw [effect.stack, BitVec.sub_sub]
    change DataPermitted authority ⟨false, s.regs.get .rsp - 80#64 + BitVec.ofNat 64 (j.val * 8), 8⟩
    exact span_contained g _ _ (by have := j.isLt; omega) false
  · intro j
    unfold stackBase
    rw [effect.stack, BitVec.sub_sub]
    change DataPermitted authority ⟨true, s.regs.get .rsp - 80#64 + BitVec.ofNat 64 (j.val * 8), 8⟩
    exact span_contained g _ _ (by have := j.isLt; omega) true
  · intro j
    rw [dest, BitVec.add_assoc, ← BitVec.ofNat_add, stack_delta]
    exact span_contained g _ _ (by have := fit dst; have := j.isLt; omega) true
  · rw [effect.stack, link_delta]
    exact span_contained g 72 8 (by decide) false

theorem StackGrants.add {base : Val} {i : Fin 24} {s : Cpu} {dst left right : Slot} {authority : Authority}
    (g : StackGrants authority (s.regs.get .rsp)) (effect : CallEffect base i s)
    (plan : argumentsAt i = workArguments (.add dst left right))
    (code : CodeAuthority (WorkImage (.add dst left right)) (calleeAddress base i) authority) :
    Crypto.Ed25519.Add.X86_64.Grants (calleeAddress base i) authority (called i s) := by
  have dstPtr : (called i s).regs.get .rdx = s.regs.get .rsp + BitVec.ofNat 64 dst.offset :=
    effect.pointers 2 dst (by rw [plan]; rfl)
  have leftPtr : (called i s).regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 left.offset :=
    effect.pointers 0 left (by rw [plan]; rfl)
  have rightPtr : (called i s).regs.get .rsi = s.regs.get .rsp + BitVec.ofNat 64 right.offset :=
    effect.pointers 1 right (by rw [plan]; rfl)
  refine ⟨code.code, ?_, ?_, ?_, ?_⟩
  · intro j valid
    simpa only [Crypto.Ed25519.Add.X86_64.leftAddr, leftPtr] using
      And.intro (g.field_byte left j valid).1 (g.field_byte left j valid).2.1
  · intro j valid
    simpa only [Crypto.Ed25519.Add.X86_64.rightAddr, rightPtr] using
      And.intro (g.field_byte right j valid).1 (g.field_byte right j valid).2.1
  · intro j valid
    simpa only [Crypto.Ed25519.Add.X86_64.resultAddr, dstPtr] using
      And.intro (g.field_byte dst j valid).1 (g.field_byte dst j valid).2.2
  · intro j valid
    simpa only [Crypto.Ed25519.Add.X86_64.stackAddr, effect.stack] using
      And.intro (g.link_byte j valid).1 (g.link_byte j valid).2.1

theorem StackGrants.sub {base : Val} {i : Fin 24} {s : Cpu} {dst left right : Slot} {authority : Authority}
    (g : StackGrants authority (s.regs.get .rsp)) (effect : CallEffect base i s)
    (plan : argumentsAt i = workArguments (.sub dst left right))
    (code : CodeAuthority (WorkImage (.sub dst left right)) (calleeAddress base i) authority) :
    Crypto.Ed25519.Sub.X86_64.Grants (calleeAddress base i) authority (called i s) := by
  have dstPtr : (called i s).regs.get .rdx = s.regs.get .rsp + BitVec.ofNat 64 dst.offset :=
    effect.pointers 2 dst (by rw [plan]; rfl)
  have leftPtr : (called i s).regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 left.offset :=
    effect.pointers 0 left (by rw [plan]; rfl)
  have rightPtr : (called i s).regs.get .rsi = s.regs.get .rsp + BitVec.ofNat 64 right.offset :=
    effect.pointers 1 right (by rw [plan]; rfl)
  refine ⟨code.code, ?_, ?_, ?_, ?_⟩
  · intro j valid
    simpa only [Crypto.Ed25519.Sub.X86_64.leftAddr, leftPtr] using
      And.intro (g.field_byte left j valid).1 (g.field_byte left j valid).2.1
  · intro j valid
    simpa only [Crypto.Ed25519.Sub.X86_64.rightAddr, rightPtr] using
      And.intro (g.field_byte right j valid).1 (g.field_byte right j valid).2.1
  · intro j valid
    simpa only [Crypto.Ed25519.Sub.X86_64.resultAddr, dstPtr] using
      And.intro (g.field_byte dst j valid).1 (g.field_byte dst j valid).2.2
  · intro j valid
    simpa only [Crypto.Ed25519.Sub.X86_64.stackAddr, effect.stack] using
      And.intro (g.link_byte j valid).1 (g.link_byte j valid).2.1

theorem StackGrants.scale {base : Val} {i : Fin 24} {s : Cpu} {dst left : Slot} {authority : Authority}
    (g : StackGrants authority (s.regs.get .rsp)) (effect : CallEffect base i s)
    (plan : argumentsAt i = workArguments (.scale dst left))
    (code : CodeAuthority (WorkImage (.scale dst left)) (calleeAddress base i) authority) :
    LeafGrants Crypto.X25519.MulA24.X86_64.leaf (calleeAddress base i) authority (called i s) := by
  have dstPtr : (called i s).regs.get .rsi = s.regs.get .rsp + BitVec.ofNat 64 dst.offset :=
    effect.pointers 1 dst (by rw [plan]; rfl)
  have srcPtr : (called i s).regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 left.offset :=
    effect.pointers 0 left (by rw [plan]; rfl)
  refine ⟨code.code, ?_, ?_, ?_⟩
  · intro j valid
    change j < 32 at valid
    change canonical ((called i s).regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      authority.readable ((called i s).regs.get .rdi + BitVec.ofNat 64 j)
    rw [srcPtr]
    exact ⟨(g.field_byte left j valid).1, (g.field_byte left j valid).2.1⟩
  · intro j valid
    change j < 32 at valid
    change canonical ((called i s).regs.get .rsi + BitVec.ofNat 64 j) = true ∧
      authority.writable ((called i s).regs.get .rsi + BitVec.ofNat 64 j)
    rw [dstPtr]
    exact ⟨(g.field_byte dst j valid).1, (g.field_byte dst j valid).2.2⟩
  · intro j valid
    simpa only [Crypto.Poly1305.X86_64.linkPtr, effect.stack] using
      And.intro (g.link_byte j valid).1 (g.link_byte j valid).2.1

private theorem StackGrants.link_separate {authority : Authority} {sp : Val} (g : StackGrants authority sp)
    (slot : Slot) :
    (⟨sp - 8#64, 8⟩ : Region).Disjoint (Crypto.X25519Cswap.fieldRegion (sp + BitVec.ofNat 64 slot.offset)) := by
  have fit : slot.offset ≤ 480 := by cases slot <;> decide
  have result := regionSlices_disjoint (callStackArea sp) 72 8 (80 + slot.offset) 32 g.valid
    (by omega) (by change 80 + slot.offset + 32 ≤ 592; omega)
  change (⟨sp - 80#64 + BitVec.ofNat 64 72, 8⟩ : Region).Disjoint
    ⟨sp - 80#64 + BitVec.ofNat 64 (80 + slot.offset), 32⟩ at result
  rw [← link_delta, ← stack_delta] at result
  exact result

theorem StackGrants.swap {base : Val} {i : Fin 24} {s : Cpu} {left right : Slot} {authority : Authority}
    (g : StackGrants authority (s.regs.get .rsp)) (effect : CallEffect base i s)
    (plan : argumentsAt i = ⟨.cswap, [left, right], true⟩) (apart : left ≠ right) :
    Crypto.X25519Cswap.X86_64.Access authority (called i s) := by
  let c := called i s
  have lp : c.regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 left.offset :=
    effect.pointers 0 left (by rw [plan]; rfl)
  have rp : c.regs.get .rsi = s.regs.get .rsp + BitVec.ofNat 64 right.offset :=
    effect.pointers 1 right (by rw [plan]; rfl)
  have link := effect.stack
  have geometry : Crypto.X25519Cswap.X86_64.Geometry c := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [lp]; exact ARM64.slot_valid left g.localValid
    · rw [rp]; exact ARM64.slot_valid right g.localValid
    · rw [lp, rp]; exact ARM64.different_slots apart
    · unfold Crypto.X25519Cswap.X86_64.returnRegion
      rw [link]
      exact stackRegion_valid (s.regs.get .rsp) 8 (by have := g.floor; omega)
    · unfold Crypto.X25519Cswap.X86_64.returnRegion
      rw [link, lp]
      exact g.link_separate left
    · unfold Crypto.X25519Cswap.X86_64.returnRegion
      rw [link, rp]
      exact g.link_separate right
  refine ⟨geometry, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hit
    obtain ⟨j, address⟩ := Crypto.ARM64.Imported.disclosure_region_offset _ p hit
    rw [address, lp]
    exact ⟨(g.field_byte left j.val j.isLt).1, (g.field_byte left j.val j.isLt).2.1⟩
  · intro p hit
    obtain ⟨j, address⟩ := Crypto.ARM64.Imported.disclosure_region_offset _ p hit
    rw [address, rp]
    exact ⟨(g.field_byte right j.val j.isLt).1, (g.field_byte right j.val j.isLt).2.1⟩
  · intro p hit
    obtain ⟨j, address⟩ := Crypto.ARM64.Imported.disclosure_region_offset _ p hit
    rw [address, lp]
    exact ⟨(g.field_byte left j.val j.isLt).1, (g.field_byte left j.val j.isLt).2.2⟩
  · intro p hit
    obtain ⟨j, address⟩ := Crypto.ARM64.Imported.disclosure_region_offset _ p hit
    rw [address, rp]
    exact ⟨(g.field_byte right j.val j.isLt).1, (g.field_byte right j.val j.isLt).2.2⟩
  · intro p hit
    obtain ⟨j, address⟩ := Crypto.ARM64.Imported.disclosure_region_offset _ p hit
    rw [address]
    change canonical (c.regs.get .rsp + BitVec.ofNat 64 j.val) = true ∧
      authority.readable (c.regs.get .rsp + BitVec.ofNat 64 j.val)
    rw [show c.regs.get .rsp = _ from link]
    exact ⟨(g.link_byte j.val j.isLt).1, (g.link_byte j.val j.isLt).2.1⟩

end Crypto.X25519.Ladder.X86_64
