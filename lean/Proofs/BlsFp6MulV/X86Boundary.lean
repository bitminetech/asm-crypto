import Proofs.BlsFp6MulV.X86Rotation

namespace Crypto.BlsFp6MulV.X86_64

open X86
open Crypto.Baseline (Region Authority)
open Crypto.BlsFp6Neg (fullRegion fp2Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def stack (s : Cpu) : Region := ⟨s.regs.get .rsp - 272#64, 272⟩
def scratch (s : Cpu) : Region := slice (stack s) 120 96
def innerStack (s : Cpu) : Region := slice (stack s) 0 112
def innerLink (s : Cpu) : Region := slice (stack s) 112 8
def frame (s : Cpu) : Region := slice (stack s) 224 48
def outerLink (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def pool (s : Cpu) : Region :=
  ⟨callee s.rip + BitVec.ofInt 64 (Crypto.BlsFp2MulNr.x86SubDelta + Crypto.BlsFpSub.x86ModulusOffset), 48⟩

open Crypto.X86_64 (byteView)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (modulusWords)

structure Boundary (s : Cpu) : Prop where
  live : s.ms = none
  inputValid : (fullRegion (input s)).Valid
  outputValid : (fullRegion (output s)).Valid
  stackValid : (stack s).Valid
  poolValid : (pool s).Valid
  linkValid : (outerLink s).Valid
  shares : output s = input s ∨ (fullRegion (output s)).Disjoint (fullRegion (input s))
  stackInput : (stack s).Disjoint (fullRegion (input s))
  stackOutput : (stack s).Disjoint (fullRegion (output s))
  stackPool : (stack s).Disjoint (pool s)
  stackLink : (stack s).Disjoint (outerLink s)
  outputLink : (fullRegion (output s)).Disjoint (outerLink s)
  outputPool : (fullRegion (output s)).Disjoint (pool s)
  canonicalInput : (readFp6 (byteView s.mem) (input s)).canonical
  modulus : readWords (byteView s.mem) (pool s).base = modulusWords
  childTarget : canonical (callee s.rip) = true
  childReturn : canonical (resume s.rip) = true
  nestedTargets : ∀ site : Crypto.BlsFp2MulNr.X86_64.CallSite, canonical (site.callee (callee s.rip)) = true
  nestedReturns : ∀ site : Crypto.BlsFp2MulNr.X86_64.CallSite, canonical (site.resume (callee s.rip)) = true
  returnCanonical : canonical (s.mem.readSize .q (outerLink s).base) = true

structure Grants (s : Cpu) (a : Authority) : Prop where
  input : Crypto.BlsFp2MulNr.X86_64.Readable a (fullRegion (X86_64.input s))
  result : Crypto.BlsFp2MulNr.X86_64.Writable a (fullRegion (output s))
  stackRead : Crypto.BlsFp2MulNr.X86_64.Readable a (stack s)
  stackWrite : Crypto.BlsFp2MulNr.X86_64.Writable a (stack s)
  link : Crypto.BlsFp2MulNr.X86_64.Readable a (outerLink s)
  modulus : Crypto.BlsFp2MulNr.X86_64.Readable a (pool s)

theorem scratch_base (s : Cpu) : (scratch s).base = temporary s := by
  simp only [scratch, slice, stack, temporary, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show -272#64 + 120#64 = -152#64 by decide]

theorem scratch_region (s : Cpu) : scratch s = fp2Region (temporary s) := by
  change Region.mk (scratch s).base 96 = _
  rw [scratch_base]; rfl

theorem frame_base (s : Cpu) : (frame s).base = s.regs.get .rsp - 48#64 := by
  simp only [frame, slice, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show -272#64 + 224#64 = -48#64 by decide]

theorem link_base (s : Cpu) : (innerLink s).base = temporary s - 8#64 := by
  simp only [innerLink, slice, stack, temporary, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem child_stack (s : Cpu) (p : Prepared s (arguments s)) :
    Crypto.BlsFp2MulNr.X86_64.stack (child s) = innerStack s := by
  unfold Crypto.BlsFp2MulNr.X86_64.stack child entered innerStack slice
  rw [Regs.get_set_same, p.rsp]
  simp [stack, temporary, BitVec.sub_sub]

theorem child_input (s : Cpu) (p : Prepared s (arguments s)) :
    Crypto.BlsFp2MulNr.X86_64.whole (Crypto.BlsFp2MulNr.X86_64.input (child s)) =
      slice (fullRegion (input s)) 192 96 := by
  change fp2Region (input (child s)) = _
  unfold input
  rw [called_register s .rsi (by decide)]
  have src : (arguments s).regs.get .rsi = s.regs.get .rsi + 192#64 := p.source
  rw [src]; rfl

theorem child_output (s : Cpu) (p : Prepared s (arguments s)) :
    Crypto.BlsFp2MulNr.X86_64.whole (Crypto.BlsFp2MulNr.X86_64.output (child s)) = scratch s := by
  change fp2Region (output (child s)) = _
  unfold output
  rw [called_register s .rdi (by decide)]
  have dst : (arguments s).regs.get .rdi = temporary s := p.target
  rw [dst, scratch_region]

theorem child_link (s : Cpu) (p : Prepared s (arguments s)) :
    Crypto.BlsFp2MulNr.X86_64.outerLink (child s) = innerLink s := by
  unfold Crypto.BlsFp2MulNr.X86_64.outerLink child entered
  rw [Regs.get_set_same, p.rsp]
  change Region.mk (temporary s - 8#64) 8 = Region.mk (innerLink s).base 8
  rw [link_base]

theorem child_pool (s : Cpu) : Crypto.BlsFp2MulNr.X86_64.pool (child s) = pool s := by
  unfold Crypto.BlsFp2MulNr.X86_64.pool Crypto.BlsFp2MulNr.X86_64.CallSite.callee child entered pool
  simp only [BitVec.add_assoc]
  rfl

theorem child_grants (s : Cpu) (b : Boundary s) (p : Prepared s (arguments s)) (a : Authority) (g : Grants s a) :
    Crypto.BlsFp2MulNr.X86_64.Grants (child s) a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [child_input s p]
    exact fun addr hit => g.input addr (slice_inside _ 192 96 b.inputValid (by change 192+96 ≤ 288; decide) (by decide) _ hit)
  · rw [child_output s p]
    exact fun addr hit => g.stackWrite addr (slice_inside _ 120 96 b.stackValid (by change 120+96 ≤ 272; decide) (by decide) _ hit)
  · have high : Crypto.BlsFp2MulNr.X86_64.field (Crypto.BlsFp2MulNr.X86_64.output (child s) + 48#64) =
        slice (stack s) 168 48 := by
      have dst := congrArg Region.base (child_output s p)
      change (child s).regs.get .rdi = (scratch s).base at dst
      change Region.mk ((child s).regs.get .rdi + 48#64) 48 = _
      rw [dst, scratch, slice, BitVec.add_assoc]; rfl
    rw [high]
    exact fun addr hit => g.stackRead addr (slice_inside _ 168 48 b.stackValid (by change 168+48 ≤ 272; decide) (by decide) _ hit)
  · rw [child_stack s p]
    exact fun addr hit => g.stackRead addr (slice_inside _ 0 112 b.stackValid (by change 0+112 ≤ 272; decide) (by decide) _ hit)
  · rw [child_stack s p]
    exact fun addr hit => g.stackWrite addr (slice_inside _ 0 112 b.stackValid (by change 0+112 ≤ 272; decide) (by decide) _ hit)
  · rw [child_link s p]
    exact fun addr hit => g.stackRead addr (slice_inside _ 112 8 b.stackValid (by change 112+8 ≤ 272; decide) (by decide) _ hit)
  · rw [child_pool]
    exact g.modulus

end Crypto.BlsFp6MulV.X86_64
