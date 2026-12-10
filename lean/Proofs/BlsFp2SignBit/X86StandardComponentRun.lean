import Proofs.BlsFp2SignBit.X86StandardComponent
import Proofs.BlsFpSignBit.X86StandardEqual

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.X86_64 (Event platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay)

variable {base : Val} {parent : Invocation base} {upper : Bool} {actual : Cpu}

structure ComponentResult (g : ChildPoint parent upper actual) (final : Cpu) : Prop where
  word : final.mem.readSize .q (localSign parent.cpu).base =
    Crypto.BlsFpSignBit.reference (readLimbs actual.mem (coefficient parent.cpu upper).base).bytes
  returns : final.rip = actual.mem.readSize .q (stack actual)
  stack : final.regs.get .rsp = stack actual + 8#64
  live : final.ms = none
  saved : ∀ r : Fin 6, final.regs.get (savedReg r) = actual.regs.get (savedReg r)
  platform : platformState final = platformState actual
  frame : ∀ p, ¬(childScope base actual).exclusive p → final.mem.read p = actual.mem.read p

def ComponentTrace (g : ChildPoint parent upper actual) (seen : List Event) : Prop :=
  ∃ a b d, Crypto.BlsFpSignBit.X86_64.StandardCall.Path g.invocation a b d ∧
    seen = Crypto.BlsFpSignBit.X86_64.StandardCall.events g.invocation a b d

theorem ComponentTrace.same_public {other : Invocation base} {t : Cpu} {x y : List Event}
    {a : ChildPoint parent upper actual} {b : ChildPoint other upper t}
    (same : Crypto.BlsFpSignBit.X86_64.StandardCall.SamePublic a.invocation b.invocation)
    (first : ComponentTrace a x) (second : ComponentTrace b y) : x = y := by
  obtain ⟨_, _, _, p, rfl⟩ := first
  obtain ⟨_, _, _, q, rfl⟩ := second
  exact Crypto.BlsFpSignBit.X86_64.StandardCall.public_trace same p q

attribute [local irreducible] Crypto.BlsFpSignBit.X86_64.StandardCall.finished

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ChildPoint.native (g : ChildPoint parent upper actual) :
    ∃ out seen, LinkedReplay (family base) parent.authority actual seen out ∧
      ComponentResult g out ∧ ComponentTrace g seen := by
  let c := g.invocation
  obtain ⟨a, b, d, path⟩ := c.native_path
  have ret := c.return_facts path.result
  have word := c.signed_word path.result
  change (Crypto.BlsFpSignBit.X86_64.StandardCall.finished c).mem.readSize .q (Crypto.BlsFpSignBit.X86_64.StandardCall.outputRegion actual).base =
    Crypto.BlsFpSignBit.reference (readLimbs actual.mem (Crypto.BlsFpSignBit.X86_64.StandardCall.inputRegion actual).base).bytes at word
  rw [g.output_region, g.input_region] at word
  refine ⟨_, _, lift_sign path.linked, ?_, ⟨a, b, d, path, rfl⟩⟩
  exact ⟨word, ret.pc, ret.stack, ret.live, ret.saved, path.linked.keeps_platform,
    fun p outside => path.linked.keeps_unwritable p (fun writes => outside writes.2)⟩

end Crypto.BlsFp2SignBit.X86_64.StandardCall
