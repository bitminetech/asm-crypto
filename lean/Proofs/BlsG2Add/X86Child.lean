import Proofs.BlsG2Add.X86Context
import Proofs.BlsG2Add.X86Add
import Proofs.BlsG2Add.X86Sub
import Proofs.BlsG2Add.X86Square
import Proofs.BlsFp2Mul.X86Trace
import Proofs.BlsG2Double.X86Child

set_option autoImplicit false

namespace Crypto.BlsG2Add.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.BlsG2Double.X86_64 (LeafTrace)
open Crypto.BlsFp6Mul (reduced)

def childOutput (stage : Stage) (s : Cpu) : Cpu :=
  match stage.callee with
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
  trace : LeafTrace s c.authority stage.callee events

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
        simp only [Stage.callee, if_pos rfl]
        exact .square inner eq trace
      exact ⟨events, by simpa only [childOutput, Stage.callee, if_pos rfl] using result⟩
    · obtain ⟨events, path, effect, ret, stack, live, saved, _, inner, eq, trace⟩ :=
        multiply_execution c placed ctx i a b sameOperand go left right
      have result : ChildResult c ⟨.mul, i, a, b⟩ s (BlsFp2Mul.X86_64.complete s) events := by
        refine ⟨path, effect, ret, stack, live, saved, ?_⟩
        simp only [Stage.callee, if_neg sameOperand]
        exact .mul inner eq trace
      exact ⟨events, by simpa only [childOutput, Stage.callee, if_neg sameOperand] using result⟩

end Crypto.BlsG2Add.X86_64
