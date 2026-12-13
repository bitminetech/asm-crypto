import Proofs.BlsFp2Inverse.X86Stage
import Proofs.BlsFp2Inverse.X86AddStage
import Proofs.BlsFp2Inverse.X86NegStage

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp2Inverse.ARM64 (MemoryStep valueAt)
open Crypto.BlsFp2Mul (FieldWrite fieldRegion)
open Crypto.BlsFpNeg (Words modulus negateWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)

open Crypto.BlsFp2Mul.X86_64 (CapturedRegisters)
open Crypto.ChaCha20.X86_64 (execute)

theorem memory_step_of_field {base : Val} {c : Invocation fast base} {s out : Cpu}
    {site : Site} {answer : Words} {backing : Arm64.Memory}
    (effect : FieldWrite backing (byteView out.mem) (site.destination.area (layout c.cpu)).base answer)
    (value : answer.value = site.value (valueAt (layout c.cpu) (byteView s.mem)))
    (apart : ∀ p, ¬(nestedFrame c.cpu).Contains p → backing.cells p = (byteView s.mem).cells p) :
    MemoryStep (layout c.cpu) (nestedFrame c.cpu) site (byteView s.mem) (byteView out.mem) := by
  refine ⟨?_, ?_⟩
  · exact (congrArg Words.value effect.result).trans value
  · intro p dst spill
    exact (effect.outside p (fun h => dst (output_area _ _ ▸ h))).trans (apart p spill)

theorem entry_byte_view {base : Val} {c : Invocation fast base} {s : Cpu}
    (site : Site) (ptrs : WrapperPointers c.cpu s) (live : s.ms = none) (p : Val)
    (outside : ¬(nestedFrame c.cpu).Contains p) :
    (byteView (actualEntry fast site base s).mem).cells p = (byteView s.mem).cells p := by
  have same := entry_cells (fast := fast) site ptrs live p outside
  simp only [byteView, Arm64.Memory.ofFn, same]

theorem finish_scalar {base : Val} {c : Invocation fast base} {s out : Cpu} {site : Site}
    {trace : List Event} (ptrs : WrapperPointers c.cpu s) (live : s.ms = none)
    (ctx : CallContext c s) (path : LinkedReplay (family fast base) c.authority s trace out)
    (ret : out.rip = (actualEntry fast site base s).mem.readSize .q ((actualEntry fast site base s).regs.get .rsp))
    (sp : out.regs.get .rsp = (actualEntry fast site base s).regs.get .rsp + 8#64)
    (input : out.regs.get .rbp = (actualEntry fast site base s).regs.get .rbp)
    (output : out.regs.get .rbx = (actualEntry fast site base s).regs.get .rbx)
    (running : out.ms = none)
    (mem : MemoryStep (layout c.cpu) (nestedFrame c.cpu) site (byteView s.mem) (byteView out.mem)) :
    Stage c site s out := by
  have regs := child_registers (fast := fast) site base ptrs live
  have stack : out.regs.get .rsp = (layout c.cpu).temporary := by
    rw [sp, regs.nested]
    change c.cpu.regs.get .rsp - 160#64 + 8#64 = c.cpu.regs.get .rsp - 152#64
    bv_omega
  exact ⟨⟨stack, input.trans (regs.input.trans ptrs.input), output.trans (regs.output.trans ptrs.output)⟩,
    keep_context ctx path, ret.trans regs.returnAddress, running, mem⟩

theorem add_memory {base : Val} {c : Invocation fast base} {s out : Cpu}
    (ptrs : WrapperPointers c.cpu s) (live : s.ms = none)
    (result : AdditionResult (actualEntry fast .norm base s) out) :
    MemoryStep (layout c.cpu) (nestedFrame c.cpu) .norm (byteView s.mem) (byteView out.mem) := by
  have regs := child_registers (fast := fast) .norm base ptrs live
  have dst : (actualEntry fast .norm base s).regs.get .rdx = ((Slot.output 0).area (layout c.cpu)).base := regs.dest
  have src : (actualEntry fast .norm base s).regs.get .rdi = ((Slot.temporary 0).area (layout c.cpu)).base ∧
      (actualEntry fast .norm base s).regs.get .rsi = ((Slot.temporary 48).area (layout c.cpu)).base := by
    simpa [Site.sources] using regs.sources
  have writes := result.effect
  rw [dst] at writes
  apply memory_step_of_field writes ?_ (entry_byte_view .norm ptrs live)
  have value := result.value
  rw [memory_words, memory_words, src.1, src.2,
    entry_value (fast := fast) .norm ptrs live (.temporary 0) (by decide),
    entry_value (fast := fast) .norm ptrs live (.temporary 48) (by decide)] at value
  exact value

theorem add_finish {base : Val} {c : Invocation fast base} {s out : Cpu} {trace : List Event}
    (ptrs : WrapperPointers c.cpu s) (live : s.ms = none)
    (ctx : CallContext c s) (path : LinkedReplay (family fast base) c.authority s trace out)
    (result : AdditionResult (actualEntry fast .norm base s) out)
    (saved : CapturedRegisters (actualEntry fast .norm base s) out) : Stage c .norm s out :=
  finish_scalar ptrs live ctx path result.returns result.stack saved.left saved.out result.live (add_memory ptrs live result)

end Crypto.BlsFp2Inverse.X86_64
