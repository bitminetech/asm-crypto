import Proofs.BlsG2Add.X86Context
import Proofs.BlsG2Add.X86Add
import Proofs.BlsG2Add.X86Sub
import Proofs.BlsG2Add.X86Square
import Proofs.BlsG2Add.X86Multiply

set_option autoImplicit false

namespace Crypto.BlsG2Add.X86_64

open Crypto.BlsG2Double (Callee residue pointRegion)

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.BlsFp6Mul (reduced)

inductive LeafTrace (s : Cpu) (authority : Authority) : Callee → List Event → Prop where
  | add {base : Val} (child : BlsFp2AddStandard.X86_64.Call hasADX base) (cpu : child.cpu = s)
      {head low middle high tail : List Event} (run : BlsFp2AddStandard.X86_64.Run child head low middle high tail) :
      LeafTrace s authority .add (BlsFp2AddStandard.X86_64.events child head low middle high tail)
  | sub {base : Val} (child : BlsFp2SubStandard.X86_64.Call hasADX base) (cpu : child.cpu = s)
      {head low middle high tail : List Event} (run : BlsFp2SubStandard.X86_64.Run child head low middle high tail) :
      LeafTrace s authority .sub (BlsFp2SubStandard.X86_64.events child head low middle high tail)
  | mul {base : Val} {events : List Event} (child : BlsFp2MulStandard.X86_64.Invocation hasADX base)
      (cpu : child.cpu = s) (seen : BlsFp2MulStandard.X86_64.CallObservation hasADX s child.authority events) :
      LeafTrace s authority .mul events
  | square {base : Val} {events : List Event} (child : BlsFp2SquareStandard.X86_64.Invocation hasADX base)
      (cpu : child.cpu = s) (seen : BlsFp2SquareStandard.X86_64.CallObservation hasADX s child.authority events) :
      LeafTrace s authority .square events

def childOutput (base : Val) (stage : Stage) (s : Cpu) : Cpu :=
  match Stage.callee stage with
  | .add => BlsFp2AddStandard.X86_64.native hasADX (Add.entry base) s
  | .sub => BlsFp2SubStandard.X86_64.native hasADX (Sub.entry base) s
  | .mul => BlsFp2MulStandard.X86_64.complete hasADX s
  | .square => BlsFp2SquareStandard.X86_64.complete hasADX s

structure ChildResult {base : Val} (c : Invocation base) (stage : Stage) (s out : Cpu) (events : List Event) : Prop where
  path : Path c.cpu c.authority s events out
  effect : StageEffect (layout c.cpu) stage (byteView s.mem) (byteView out.mem)
  ret : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = (layout c.cpu).work
  live : out.ms = none
  saved : ∀ k : Fin 6, out.regs.get (savedReg k) = s.regs.get (savedReg k)
  trace : LeafTrace s c.authority (Stage.callee stage) events

theorem run_child {base : Val} (c : Invocation base) {s : Cpu} (stage : Stage)
    (placed : Placed c.cpu s) (ctx : Context base s) (go : Located base c.cpu s stage)
    (fresh : stage.fresh)
    (left : reduced (operandValue (layout c.cpu) (byteView s.mem) stage.left))
    (right : reduced (operandValue (layout c.cpu) (byteView s.mem) stage.right)) :
    ∃ events, ChildResult c stage s (childOutput base stage s) events := by
  rcases stage with ⟨op, i, a, b⟩
  cases op
  · obtain ⟨head, low, middle, high, tail, run, path, effect, ret, stack, live, saved⟩ :=
      Add.execute c placed ctx i a b go fresh left right
    exact ⟨_, path, effect, ret, stack, live, saved, .add _ rfl run⟩
  · obtain ⟨head, low, middle, high, tail, run, path, effect, ret, stack, live, saved⟩ :=
      Sub.execute c placed ctx i a b go fresh left right
    exact ⟨_, path, effect, ret, stack, live, saved, .sub _ rfl run⟩
  · by_cases sameOperand : a = b
    · subst b
      let child := BlsFp2SquareStandard.X86_64.clipped (square_resources c placed ctx i a go fresh left)
      obtain ⟨events, path, effect, ret, stack, live, saved, trace⟩ :=
        square_execution c placed ctx i a go fresh left
      have result : ChildResult c ⟨.mul, i, a, a⟩ s (BlsFp2SquareStandard.X86_64.complete hasADX s) events := by
        refine ⟨path, effect, ret, stack, live, saved, ?_⟩
        simp only [Stage.callee, if_pos rfl]
        exact .square child rfl trace
      exact ⟨events, by simpa only [childOutput, Stage.callee, if_pos rfl] using result⟩
    · let child := BlsFp2MulStandard.X86_64.clipped (multiply_resources c placed ctx i a b sameOperand go fresh left right)
      obtain ⟨events, path, effect, ret, stack, live, saved, trace⟩ :=
        multiply_execution c placed ctx i a b sameOperand go fresh left right
      have result : ChildResult c ⟨.mul, i, a, b⟩ s (BlsFp2MulStandard.X86_64.complete hasADX s) events := by
        refine ⟨path, effect, ret, stack, live, saved, ?_⟩
        simp only [Stage.callee, if_neg sameOperand]
        exact .mul child rfl trace
      exact ⟨events, by simpa only [childOutput, Stage.callee, if_neg sameOperand] using result⟩

end Crypto.BlsG2Add.X86_64
