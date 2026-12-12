import Proofs.BlsFp2MulFpStandard.X86Calls

namespace Crypto.BlsFp2MulFpStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)

def childScratch (s : Cpu) : Region := ⟨s.regs.get .rsp - 56#64, 56⟩
def childLink (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def childOut (s : Cpu) : Region := ⟨s.regs.get .rdx, 48⟩

theorem weaken {sha : Bool} {base : Val} {a b : Authority} {s t : Cpu} {events : List Event}
    (run : LinkedReplay (family sha base) a s events t) (rights : Subset a b) :
    LinkedReplay (family sha base) b s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken rights grants) ih

structure ScalarEffects {sha : Bool} {base : Val} {c : Call sha base} {hi : Bool} {s : Cpu}
    (ready : Ready c hi s) (out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = resume base hi
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp - 24#64
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  value : (memoryWords out (lane (dst c.cpu) hi).base).value =
    referenceValue (memoryWords c.cpu (lane (left c.cpu) hi).base).value (memoryWords c.cpu (right c.cpu).base).value
  frame : ∀ p, ¬(childScratch s).Contains p → ¬(childOut s).Contains p → out.mem.read p = s.mem.read p

end Crypto.BlsFp2MulFpStandard.X86_64
