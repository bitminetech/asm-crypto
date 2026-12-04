import Proofs.BlsFp2Neg.X86Result
import Proofs.BlsFp6Neg.NestedRegions

namespace Crypto.BlsFp6Neg.X86_64

open X86
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Neg.X86_64 (Boundary fullRun readCoefficients subtracted destination scratch outerLink
  highReturn serial upper_effect final_words outside_scratch_and_output)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.X86_64 (savedReg byteView byteView_read)

structure CoefficientEffect (s out : Cpu) : Prop where
  value : readCoefficients out (destination s).base = subtracted s
  pc : out.rip = s.mem.readSize .q (outerLink s).base
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  frame : ∀ p, ¬(destination s).Contains p → ¬(scratch s).Contains p → out.mem.read p = s.mem.read p

set_option maxRecDepth 8192 in
theorem coefficient_effect (s : Cpu) (b : Boundary s) : CoefficientEffect s (fullRun s) := by
  have result := serial s b
  refine ⟨final_words s b, result.pc, result.stack, result.live, result.saved, ?_⟩
  intro p notOutput notFrame
  have size : 96 ≤ (p - (destination s).base).toNat :=
    caller_outside_delta _ b.dstValid p notOutput
  have frameSize : 64 ≤ (p - (scratch s).base).toNat :=
    caller_outside_delta _ b.scratchValid p notFrame
  have noWrite : byteView (fullRun s).mem = byteView (highReturn s).mem :=
    result.memory.trans (upper_effect s b).memory.symm
  have same : (fullRun s).mem.read p = (highReturn s).mem.read p := by
    simpa only [byteView_read] using congrArg (fun m : Arm64.Memory => m.read8 p) noWrite
  exact same.trans (outside_scratch_and_output s b p size frameSize)

end Crypto.BlsFp6Neg.X86_64
