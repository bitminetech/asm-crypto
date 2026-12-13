import Proofs.BlsFp2Inverse.X86Memory
import Proofs.BlsFp2Inverse.X86WrapperFrame

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp2Inverse.ARM64 (MemoryStep valueAt)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpInverse.X86_64.Standard (SerialResult)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)

structure Stage {base : Val} (c : Invocation fast base) (site : Site) (before after : Cpu) : Prop where
  ptrs : WrapperPointers c.cpu after
  context : CallContext c after
  pc : after.rip = resume site base
  live : after.ms = none
  transaction : MemoryStep (layout c.cpu) (nestedFrame c.cpu) site (byteView before.mem) (byteView after.mem)

theorem inverse_norm_value {base : Val} {c : Invocation fast base} {s : Cpu}
    (ptrs : WrapperPointers c.cpu s) (live : s.ms = none) :
    Crypto.BlsFpInverse.X86_64.Standard.inputValue (actualEntry fast .invertNorm base s) =
      valueAt (layout c.cpu) (byteView s.mem) (.output 0) := by
  have called := (child_registers (fast := fast) .invertNorm base ptrs live).sources
  have source : (actualEntry fast .invertNorm base s).regs.get .rdi =
      ((Slot.output 0).area (layout c.cpu)).base := by simpa [Site.sources] using called
  unfold Crypto.BlsFpInverse.X86_64.Standard.inputValue Crypto.BlsFpInverse.X86_64.Standard.inputArea
  rw [show (⟨(actualEntry fast .invertNorm base s).regs.get .rdi, 48⟩ : Region).base =
    ((Slot.output 0).area (layout c.cpu)).base from source]
  exact entry_value (fast := fast) .invertNorm ptrs live (.output 0) (by decide)

theorem inverse_memory {base : Val} {c : Invocation fast base} {s out : Cpu}
    (ptrs : WrapperPointers c.cpu s) (live : s.ms = none)
    (atEntry : InverseAt c (actualEntry fast .invertNorm base s))
    (ctx : CallContext c (actualEntry fast .invertNorm base s))
    (result : SerialResult (inverseInvocation c _ atEntry ctx) out) :
    MemoryStep (layout c.cpu) (nestedFrame c.cpu) .invertNorm (byteView s.mem) (byteView out.mem) := by
  let entry := actualEntry fast .invertNorm base s
  have value := result.value
  change (readLimbs out.mem (Crypto.BlsFpInverse.X86_64.Standard.outputArea entry).base).value =
    scalarInverse (Crypto.BlsFpInverse.X86_64.Standard.inputValue entry) at value
  rw [inverse_destination atEntry, inverse_norm_value ptrs live, limbs_view] at value
  refine ⟨?_, ?_⟩
  · exact value
  · intro p outDest outSpill
    have keeps := result.frame p
      (fun h => outSpill (regionSlice_inside (nestedFrame c.cpu) 0 1000 (nestedFrame_valid c)
        (by change 0 + 1000 ≤ 1008; decide) p (by
          change (Crypto.BlsFpInverse.X86_64.Standard.frame entry).Contains p at h
          rw [inverse_stack atEntry] at h
          change (regionSlice (nestedFrame c.cpu) 0 1000).Contains p
          have same : regionSlice (nestedFrame c.cpu) 0 1000 = regionSlice (frame c.cpu) 0 1000 := by
            change (⟨(frame c.cpu).base + 0#64 + 0#64, 1000⟩ : Region) =
              ⟨(frame c.cpu).base + 0#64, 1000⟩
            rw [BitVec.add_zero]
          rwa [same])))
      (fun h => outDest (inverse_destination atEntry ▸ h))
    have unchanged := keeps.trans (entry_cells (fast := fast) .invertNorm ptrs live p outSpill)
    simp only [byteView, Arm64.Memory.ofFn, unchanged]

theorem finish_inverse {base : Val} {c : Invocation fast base} {s out : Cpu} {events : List Event}
    (ptrs : WrapperPointers c.cpu s) (live : s.ms = none)
    (atEntry : InverseAt c (actualEntry fast .invertNorm base s))
    (ctx : CallContext c (actualEntry fast .invertNorm base s))
    (result : SerialResult (inverseInvocation c _ atEntry ctx) out)
    (path : LinkedReplay (family fast base) c.authority s events out) (startCtx : CallContext c s) :
    Stage c .invertNorm s out := by
  have regs := child_registers (fast := fast) .invertNorm base ptrs live
  have rbp : out.regs.get .rbp = s.regs.get .rbp :=
    (result.preserved 1).trans regs.input
  have rbx : out.regs.get .rbx = s.regs.get .rbx :=
    (result.preserved 0).trans regs.output
  have sp := result.stack
  change out.regs.get .rsp = (actualEntry fast .invertNorm base s).regs.get .rsp + 8#64 at sp
  rw [regs.nested] at sp
  have tmp : out.regs.get .rsp = (layout c.cpu).temporary := by
    rw [sp]
    change c.cpu.regs.get .rsp - 160#64 + 8#64 = c.cpu.regs.get .rsp - 152#64
    bv_omega
  exact ⟨⟨tmp, rbp.trans ptrs.input, rbx.trans ptrs.output⟩,
    keep_context startCtx path, result.pc.trans atEntry.link, result.live, inverse_memory ptrs live atEntry ctx result⟩

end Crypto.BlsFp2Inverse.X86_64
