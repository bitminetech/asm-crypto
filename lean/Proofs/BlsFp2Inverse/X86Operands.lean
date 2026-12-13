import Proofs.BlsFp2Inverse.X86Windows

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}

structure WrapperPointers (initial current : Cpu) : Prop where
  work : current.regs.get .rsp = (layout initial).temporary
  input : current.regs.get .rbp = (layout initial).input
  output : current.regs.get .rbx = (layout initial).output

theorem resolve_pointer {initial current : Cpu} (ptrs : WrapperPointers initial current) (slot : Slot) :
    resolved current slot = (slot.area (layout initial)).base := by
  cases slot <;> simp only [resolved, Slot.area, Crypto.HMACSHA256.regionSlice,
    inputArea, temporaryArea, outputArea, ptrs.input, ptrs.work, ptrs.output]

structure ChildRegisters (fast : Bool) (site : Site) (base : Val) (initial before entry : Cpu) : Prop where
  pc : entry.rip = target fast site base
  live : entry.ms = none
  nested : entry.regs.get .rsp = initial.regs.get .rsp - 160#64
  input : entry.regs.get .rbp = before.regs.get .rbp
  output : entry.regs.get .rbx = before.regs.get .rbx
  returnAddress : entry.mem.readSize .q (entry.regs.get .rsp) = resume site base
  dest : (entry.regs.get (if site = .invertNorm ∨ site = .imag then .rsi else .rdx)) =
    (site.destination.area (layout initial)).base
  sources : ((List.zip [GPR.rdi, .rsi] site.sources).all
    fun (reg, slot) => entry.regs.get reg == (slot.area (layout initial)).base) = true

set_option maxRecDepth 18000 in
theorem child_registers (site : Site) (base : Val) {initial before : Cpu}
    (ptrs : WrapperPointers initial before) (live : before.ms = none) :
    ChildRegisters fast site base initial before (actualEntry fast site base before) := by
  let next := actualArgs site before
  have args := arguments_effect site before live
  have sp : next.regs.get .rsp = (layout initial).temporary := args.stack.trans ptrs.work
  have values := args.registers
  change ((List.zip [GPR.rdi, .rsi, .rdx] site.arguments).all fun (reg, slot) =>
    next.regs.get reg == resolved before slot) = true at values
  simp only [resolve_pointer ptrs] at values
  dsimp only [next] at values
  refine ⟨rfl, args.live, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (next.regs.set .rsp (next.regs.get .rsp - 8#64)).get .rsp = _
    rw [Regs.get_set_same, sp]
    simp [layout, BitVec.sub_sub]
  · simpa [actualEntry, entered, Regs.get_set_ne] using args.input
  · simpa [actualEntry, entered, Regs.get_set_ne] using args.output
  · change (next.mem.writeSize .q (next.regs.get .rsp - 8#64) (resume site base)).readSize .q
      ((next.regs.set .rsp (next.regs.get .rsp - 8#64)).get .rsp) = _
    rw [Regs.get_set_same, readSize_writeSize_q]
  · cases site <;> simp_all (config := {decide := true})
      [actualEntry, entered, Regs.get_set_ne, Site.arguments, Site.destination]
  · cases site <;> simp_all (config := {decide := true})
      [actualEntry, entered, Regs.get_set_ne, Site.arguments, Site.sources]

end Crypto.BlsFp2Inverse.X86_64
