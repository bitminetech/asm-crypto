import Proofs.BlsFp2Inverse.X86AddOperands
import Proofs.BlsFp2Inverse.ARMMemoryFlow
import Proofs.X86_64.Memory64

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (byteView byteView_read64 Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (store64_outside)

theorem limbs_view (m : Mem) (p : Val) :
    readLimbs m p = Crypto.BlsFpNeg.ARM64.readWords (byteView m) p := by
  simp only [readLimbs, Crypto.BlsFpNeg.ARM64.readWords, byteView_read64]
  rfl

theorem memory_words (s : Cpu) (p : Val) :
    Crypto.BlsFpNeg.X86_64.memoryWords s p = readLimbs s.mem p := rfl

theorem output_area (l : Layout) (site : Site) :
    Crypto.BlsFp2Mul.fieldRegion (site.destination.area l).base = site.destination.area l := by
  cases site <;> rfl

theorem entry_cells {base : Val} {c : Invocation fast base} {s : Cpu}
    (site : Site) (ptrs : WrapperPointers c.cpu s) (live : s.ms = none) (p : Val)
    (outside : ¬(nestedFrame c.cpu).Contains p) :
    (actualEntry fast site base s).mem.read p = s.mem.read p := by
  have args := arguments_effect site s live
  have addr : (actualArgs site s).regs.get .rsp - 8#64 = (nestedReturn c.cpu).base := by
    have stack := (child_registers (fast := fast) site base ptrs live).nested
    rw [nested_return_base stack]
    change (actualArgs site s).regs.get .rsp - 8#64 =
      ((actualArgs site s).regs.set .rsp ((actualArgs site s).regs.get .rsp - 8#64)).get .rsp
    rw [Regs.get_set_same]
  have past := caller_outside_delta _ (nested_return_valid c) p
    (fun hit => outside (nested_return_inside c p hit))
  change ((actualArgs site s).mem.writeSize .q ((actualArgs site s).regs.get .rsp - 8#64)
    (resume site base)).read p = _
  rw [addr, store64_outside _ _ _ _ past, args.memory]

theorem entry_slot {base : Val} {c : Invocation fast base} {s : Cpu}
    (site : Site) (ptrs : WrapperPointers c.cpu s) (live : s.ms = none) (slot : Slot) (known : slot.tracked) :
    readLimbs (actualEntry fast site base s).mem (slot.area (layout c.cpu)).base =
      readLimbs s.mem (slot.area (layout c.cpu)).base :=
  Crypto.BlsFpInverse.X86_64.Standard.limbs_kept _ _ _ (slot_valid (valid_layout c) slot known)
    (by rw [slot_bytes]) (fun p inside => entry_cells site ptrs live p
      (fun spill => nestedFrame_apart_slot c slot known p ⟨spill, inside⟩))

theorem entry_value {base : Val} {c : Invocation fast base} {s : Cpu}
    (site : Site) (ptrs : WrapperPointers c.cpu s) (live : s.ms = none) (slot : Slot) (known : slot.tracked) :
    (readLimbs (actualEntry fast site base s).mem (slot.area (layout c.cpu)).base).value =
      ARM64.valueAt (layout c.cpu) (byteView s.mem) slot := by
  rw [entry_slot site ptrs live slot known, limbs_view, ARM64.valueAt, if_pos known]
  rfl

theorem slot_nested_apart {base : Val} (c : Invocation fast base) (slot : Slot) (known : slot.tracked) :
    (slot.area (layout c.cpu)).Disjoint (nestedFrame c.cpu) :=
  fun p both => nestedFrame_apart_slot c slot known p both.symm

end Crypto.BlsFp2Inverse.X86_64
