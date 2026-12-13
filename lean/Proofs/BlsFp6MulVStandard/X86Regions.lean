import Proofs.BlsFp6MulVStandard.X86Entry
import Proofs.BlsFp2MulNrStandard.X86Resources
import Proofs.BlsFp12Conjugate.Fp6Memory

namespace Crypto.BlsFp6MulVStandard.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.BlsFp6Neg (fullRegion fp2Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

def stack (s : Cpu) : Region := ⟨s.regs.get .rsp - 192#64, 192⟩
def fp2Frame (s : Cpu) := slice (stack s) 0 32
def fp2Link (s : Cpu) := slice (stack s) 32 8
def scratch (s : Cpu) := slice (stack s) 40 96
def frame (s : Cpu) := slice (stack s) 144 48
def outerLink (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

theorem scratch_base (s : Cpu) : (scratch s).base = temporary s := by
  simp only [scratch, slice, stack, temporary, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show -192#64 + 40#64 = -152#64 by decide]

theorem scratch_region (s : Cpu) : scratch s = fp2Region (temporary s) := by
  change Region.mk (scratch s).base 96 = _
  rw [scratch_base]; rfl

theorem frame_base (s : Cpu) : (frame s).base = s.regs.get .rsp - 48#64 := by
  simp only [frame, slice, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show -192#64 + 144#64 = -48#64 by decide]

theorem child_stack (sha : Bool) (s : Cpu) (p : Prepared s (arguments s)) :
    Crypto.BlsFp2MulNrStandard.X86_64.frame (child sha s) = fp2Frame s := by
  unfold Crypto.BlsFp2MulNrStandard.X86_64.frame child entered fp2Frame slice
  rw [Regs.get_set_same, p.rsp]
  simp [stack, temporary, BitVec.sub_sub]

theorem child_input (sha : Bool) (s : Cpu) (p : Prepared s (arguments s)) :
    Crypto.BlsFp2MulNrStandard.X86_64.left (child sha s) = slice (fullRegion (input s)) 192 96 := by
  change fp2Region (input (child sha s)) = _
  unfold input
  rw [called_register sha s .rdi (by decide)]
  have src : (arguments s).regs.get .rdi = s.regs.get .rdi + 192#64 := p.source
  rw [src]; rfl

theorem child_out (sha : Bool) (s : Cpu) (p : Prepared s (arguments s)) :
    Crypto.BlsFp2MulNrStandard.X86_64.dst (child sha s) = scratch s := by
  change fp2Region (output (child sha s)) = _
  unfold output
  rw [called_register sha s .rsi (by decide)]
  have dst : (arguments s).regs.get .rsi = temporary s := p.target
  rw [dst, scratch_region]

theorem child_link (sha : Bool) (s : Cpu) (p : Prepared s (arguments s)) :
    Crypto.BlsFp2MulNrStandard.X86_64.outerLink (child sha s) = fp2Link s := by
  unfold Crypto.BlsFp2MulNrStandard.X86_64.outerLink child entered
  rw [Regs.get_set_same, p.rsp]
  simp only [fp2Link, slice, stack, temporary, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem upper_reload (sha : Bool) (s : Cpu) (p : Prepared s (arguments s)) :
    Crypto.BlsFp2MulNrStandard.X86_64.lane (Crypto.BlsFp2MulNrStandard.X86_64.dst (child sha s)) true =
      slice (stack s) 88 48 := by
  rw [child_out sha s p]
  simp only [Crypto.BlsFp2MulNrStandard.X86_64.lane, Crypto.BlsFp2MulNrStandard.X86_64.offset,
    if_true, scratch, Crypto.HMACSHA256.regionSlice, slice, BitVec.add_assoc]
  rfl

end Crypto.BlsFp6MulVStandard.X86_64
