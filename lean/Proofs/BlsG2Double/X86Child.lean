import Proofs.BlsG2Double.X86Context
import Proofs.BlsG2Double.X86Add
import Proofs.BlsG2Double.X86Sub
import Proofs.BlsG2Double.X86Square
import Proofs.BlsFp2Mul.X86Trace

set_option autoImplicit false

namespace Crypto.BlsG2Double.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.BlsG1Double (Stage)
open Crypto.BlsFp6Mul (reduced)

inductive LeafTrace (s : Cpu) (authority : Authority) : Callee → List Event → Prop where
  | add {trace : BlsFp2Add.X86_64.Trace} : BlsFp2Add.X86_64.Boundary s →
      BlsFp2Add.X86_64.Routes s authority trace → LeafTrace s authority .add trace.events
  | sub {trace : BlsFp2Sub.X86_64.Trace} : BlsFp2Sub.X86_64.Boundary s →
      BlsFp2Sub.X86_64.Routes s authority trace → LeafTrace s authority .sub trace.events
  | mul {base : Val} {events : List Event} (call : BlsFp2Mul.X86_64.Invocation base) (entry : call.cpu = s) :
      BlsFp2Mul.X86_64.CallObservation call.cpu call.authority events → LeafTrace s authority .mul events
  | square {base : Val} {events : List Event} (call : BlsFp2Square.X86_64.Invocation base) (entry : call.cpu = s) :
      BlsFp2Square.X86_64.CallObservation call.cpu call.authority events → LeafTrace s authority .square events

def childOutput (stage : Stage) (s : Cpu) : Cpu :=
  match callee stage with
  | .add => BlsFp2Add.X86_64.fullRun s
  | .sub => BlsFp2Sub.X86_64.fullRun s
  | .mul => BlsFp2Mul.X86_64.complete s
  | .square => BlsFp2Square.X86_64.complete s

structure ChildResult {base : Val} (c : Invocation base) (stage : Stage) (s out : Cpu) (events : List Event) : Prop where
  path : Path c.cpu c.authority s events out
  effect : StageEffect (layout c.cpu) stage (byteView s.mem) (byteView out.mem)
  ret : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = (layout c.cpu).work
  live : out.ms = none
  saved : ∀ k : Fin 6, out.regs.get (savedReg k) = s.regs.get (savedReg k)
  trace : LeafTrace s c.authority (callee stage) events

theorem run_child {base : Val} (c : Invocation base) {s : Cpu} (stage : Stage)
    (placed : Placed c.cpu s) (ctx : Context base s) (go : Located base c.cpu s stage)
    (left : reduced (operandValue (layout c.cpu) (byteView s.mem) stage.left))
    (right : reduced (operandValue (layout c.cpu) (byteView s.mem) stage.right)) :
    ∃ events, ChildResult c stage s (childOutput stage s) events := by
  rcases stage with ⟨op, i, a, b⟩
  cases op
  · obtain ⟨trace, route, path, effect, ret, stack, live, saved⟩ := Add.execute c placed ctx i a b go left right
    obtain ⟨boundary, _, _⟩ := Add.inputs c placed ctx i a b go left right
    exact ⟨trace.events, path, effect, ret, stack, live, saved, .add boundary route⟩
  · obtain ⟨trace, route, path, effect, ret, stack, live, saved⟩ := Sub.execute c placed ctx i a b go left right
    obtain ⟨boundary, _, _⟩ := Sub.inputs c placed ctx i a b go left right
    exact ⟨trace.events, path, effect, ret, stack, live, saved, .sub boundary route⟩
  · by_cases sameOperand : a = b
    · subst b
      obtain ⟨events, path, effect, ret, stack, live, saved, _, inner, eq, trace⟩ :=
        square_execution c placed ctx i a go left
      have result : ChildResult c ⟨.mul, i, a, a⟩ s (BlsFp2Square.X86_64.complete s) events := by
        refine ⟨path, effect, ret, stack, live, saved, ?_⟩
        simp only [callee, if_pos rfl]
        exact .square inner eq trace
      exact ⟨events, by simpa only [childOutput, callee, if_pos rfl] using result⟩
    · obtain ⟨events, path, effect, ret, stack, live, saved, _, inner, eq, trace⟩ :=
        multiply_execution c placed ctx i a b sameOperand go left right
      have result : ChildResult c ⟨.mul, i, a, b⟩ s (BlsFp2Mul.X86_64.complete s) events := by
        refine ⟨path, effect, ret, stack, live, saved, ?_⟩
        simp only [callee, if_neg sameOperand]
        exact .mul inner eq trace
      exact ⟨events, by simpa only [childOutput, callee, if_neg sameOperand] using result⟩

end Crypto.BlsG2Double.X86_64
