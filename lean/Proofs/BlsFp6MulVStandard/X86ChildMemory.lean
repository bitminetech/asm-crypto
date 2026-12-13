import Proofs.BlsFp6MulVStandard.X86Regions

namespace Crypto.BlsFp6MulVStandard.X86_64

open X86
open Crypto.Baseline (Region Authority)
open Crypto.X86_64 (byteView byteView_write64 savedReg)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_memory frame_saved_outside savedBase)
open Crypto.BlsFp6Neg (fullRegion fp2Region readFp2 readFp6 fp2_bytes_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint words_agree)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000
attribute [local irreducible] arguments

theorem link_base (s : Cpu) : (fp2Link s).base = temporary s - 8#64 := by
  simp only [fp2Link, slice, stack, temporary, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem pushes_outside (s : Cpu) (valid : (stack s).Valid) (addr : Val) (away : ¬(frame s).Contains addr) :
    (byteView (pushedMemory s 6)).cells addr = (byteView s.mem).cells addr := by
  have slotValid := slice_valid (stack s) 144 48 valid (by change 144+48 ≤ 192; decide) (by decide)
  have dist := caller_outside_delta _ slotValid addr away
  change 48 ≤ (addr - (frame s).base).toNat at dist
  rw [frame_base] at dist
  have bytes := frame_saved_outside .entry s addr dist
  rw [frame_saved_memory] at bytes
  exact congrArg (fun value => some (none,value)) bytes

theorem child_memory (sha : Bool) (s : Cpu) (p : Prepared s (arguments s)) :
    byteView (child sha s).mem = (byteView (pushedMemory s 6)).write64 (fp2Link s).base (resume s.rip) := by
  unfold child entered
  change byteView ((arguments s).mem.writeSize .q ((arguments s).regs.get .rsp - 8#64) (resume s.rip)) = _
  rw [byteView_write64, p.mem, p.rsp, link_base]

theorem before_child_outside (sha : Bool) (s : Cpu) (valid : (stack s).Valid) (p : Prepared s (arguments s)) (addr : Val)
    (away : ¬(stack s).Contains addr) : (byteView (child sha s).mem).cells addr = (byteView s.mem).cells addr := by
  have slot := slice_valid (stack s) 32 8 valid (by change 32+8 ≤ 192; decide) (by decide)
  have distance := caller_outside_delta _ slot addr (fun hit => away (slice_inside _ 32 8 valid
    (by change 32+8 ≤ 192; decide) (by decide) _ hit))
  rw [child_memory sha s p]
  exact (write64_cells_outside _ _ _ _ distance).trans (pushes_outside s valid addr
    (fun hit => away (slice_inside _ 144 48 valid (by change 144+48 ≤ 192; decide) (by decide) _ hit)))

theorem child_inputs (sha : Bool) (s : Cpu) (valid : (stack s).Valid)
    (srcValid : (fullRegion (input s)).Valid) (apart : (stack s).Disjoint (fullRegion (input s)))
    (p : Prepared s (arguments s)) :
    readFp2 (byteView (child sha s).mem) (Crypto.BlsFp2MulNrStandard.X86_64.left (child sha s)).base =
      (readFp6 (byteView s.mem) (input s)).c2 := by
  rw [child_input sha s p]
  change readFp2 (byteView (child sha s).mem) (input s + 192#64) = readFp2 (byteView s.mem) (input s + 192#64)
  apply fp2_bytes_agree _ _ (slice_valid (fullRegion (input s)) 192 96 srcValid
    (by change 192+96 ≤ 288; decide) (by decide))
  intro addr hit
  exact before_child_outside sha s valid p addr (fun entered => apart addr
    ⟨entered,slice_inside _ 192 96 srcValid (by change 192+96 ≤ 288; decide) (by decide) _ hit⟩)

end Crypto.BlsFp6MulVStandard.X86_64
