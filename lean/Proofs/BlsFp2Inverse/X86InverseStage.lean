import Proofs.BlsFp2Inverse.X86Operands

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)

theorem inverse_at {base : Val} {c : Invocation base} {before : Cpu}
    (ptrs : WrapperPointers c.cpu before) (live : before.ms = none)
    (norm : Crypto.BlsFpInverse.X86_64.inputValue (actualEntry .invertNorm base before) <
      Crypto.BlsFpNeg.modulus) :
    InverseAt c (actualEntry .invertNorm base before) := by
  have regs := child_registers .invertNorm base ptrs live
  refine ⟨regs.pc, regs.live, ?_, ?_, regs.nested, regs.returnAddress, norm⟩
  · simpa [Site.sources, Slot.area, outputArea, Crypto.HMACSHA256.regionSlice] using regs.sources
  · simpa [Site.destination, Slot.area, temporaryArea, Crypto.HMACSHA256.regionSlice] using regs.dest

theorem pair_inverse {base : Val} {c d : Invocation base} {s t : Cpu}
    (atS : InverseAt c s) (atT : InverseAt d t)
    (contextS : CallContext c s) (contextT : CallContext d t)
    (stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp)
    (output : (layout c.cpu).output = (layout d.cpu).output) :
    let invS := inverseInvocation c s atS contextS
    let invT := inverseInvocation d t atT contextT
    ∃ oS oT events, events.length ≤ Crypto.BlsFpInverse.X86_64.instructionBound ∧
      LinkedReplay (family base) c.authority s events oS ∧
      LinkedReplay (family base) d.authority t events oT ∧
      Crypto.BlsFpInverse.X86_64.SerialResult invS oS ∧
      Crypto.BlsFpInverse.X86_64.SerialResult invT oT := by
  have same : Crypto.BlsFpInverse.X86_64.SamePublic
      (inverseInvocation c s atS contextS) (inverseInvocation d t atT contextT) := by
    constructor
    · change s.regs.get .rsp = t.regs.get .rsp
      rw [atS.stack, atT.stack, stack]
    · change s.regs.get .rdi = t.regs.get .rdi
      rw [atS.source, atT.source, output]
    · change s.regs.get .rsi = t.regs.get .rsi
      rw [atS.destination, atT.destination]
      exact congrArg (fun sp => sp - 152#64) stack
    · exact atS.link.trans atT.link.symm
  obtain ⟨oS, oT, trace, bound, runS, runT, resultS, resultT⟩ :=
    Crypto.BlsFpInverse.X86_64.paired same
  exact ⟨oS, oT, trace, bound, lift_authority (lift_inverse runS),
    lift_authority (lift_inverse runT), resultS, resultT⟩

end Crypto.BlsFp2Inverse.X86_64
