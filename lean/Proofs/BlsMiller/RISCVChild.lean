import Proofs.BlsMiller.RISCVAdd
import Proofs.BlsMiller.RISCVSub
import Proofs.BlsMiller.RISCVMul
import Proofs.BlsMiller.RISCVSquare
import Proofs.BlsMiller.RISCVScale
import Proofs.BlsMiller.RISCVNeg
import Proofs.BlsFp2MulStandard.RISCVEqual
import Proofs.BlsFp2SquareStandard.RISCVEqual
import Proofs.BlsFp2NegStandard.RISCVPath

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5800000
namespace Crypto.BlsMiller.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (observations_length)

noncomputable def events (op : BlsMiller.Op) (s : CPU) : List (List Access) :=
  match op with
  | .mul => Mul.events s
  | .square => Square.events s
  | .add => BlsFp2AddStandard.RISCV64.trace s
  | .sub => BlsFp2SubStandard.RISCV64.trace s
  | .scaleX | .scaleY => BlsFp2MulFpStandard.RISCV64.trace s
  | .neg => BlsFp2NegStandard.RISCV64.observation s

def count : BlsMiller.Op → Nat
  | .mul => BlsFp2MulStandard.RISCV64.traceCount
  | .square => BlsFp2SquareStandard.RISCV64.traceCount
  | .add => BlsFp2AddStandard.RISCV64.stepCount
  | .sub => BlsFp2SubStandard.RISCV64.stepCount
  | .scaleX | .scaleY => BlsFp2MulFpStandard.RISCV64.stepCount
  | .neg => 175

theorem events_count (op : BlsMiller.Op) (s : CPU) : (events op s).length = count op := by
  cases op with
  | mul => exact BlsFp2MulStandard.RISCV64.trace_count _
  | square => exact BlsFp2SquareStandard.RISCV64.trace_count _
  | add => exact BlsFp2AddStandard.RISCV64.trace_size _
  | sub => exact BlsFp2SubStandard.RISCV64.trace_size _
  | scaleX | scaleY => exact BlsFp2MulFpStandard.RISCV64.trace_size _
  | neg =>
    simp only [events,BlsFp2NegStandard.RISCV64.observation,List.length_append,observations_length]
    decide +kernel

variable {k : Bool} {start other s t : CPU} {l : Layout} {own : Nat} {stage : Stage}

theorem Call.run (c : Call k start l own s stage) :
    Returns k start l s stage (events stage.op s) := by
  obtain ⟨op,a,b,d⟩ := stage
  cases op with
  | mul => exact Mul.execute c
  | square => exact Square.execute c
  | add => exact Add.execute c
  | sub => exact Sub.execute c
  | neg => exact Neg.execute c
  | scaleX => exact Scale.execute (y := false) c
  | scaleY => exact Scale.execute (y := true) c

private theorem mul_public {a b : Addr} (one : BlsFp2MulStandard.RISCV64.Invocation a)
    (two : BlsFp2MulStandard.RISCV64.Invocation b) (same : BlsFp2MulStandard.RISCV64.SamePublic one.cpu two.cpu) :
    BlsFp2MulStandard.RISCV64.trace one.cpu = BlsFp2MulStandard.RISCV64.trace two.cpu := by
  have eq := one.pc.symm.trans (same.pc.trans two.pc)
  cases eq
  exact BlsFp2MulStandard.RISCV64.public_trace one two same

private theorem square_public {a b : Addr} (one : BlsFp2SquareStandard.RISCV64.Invocation a)
    (two : BlsFp2SquareStandard.RISCV64.Invocation b) (same : BlsFp2SquareStandard.RISCV64.SamePublic one.cpu two.cpu) :
    BlsFp2SquareStandard.RISCV64.trace one.cpu = BlsFp2SquareStandard.RISCV64.trace two.cpu := by
  have eq := one.pc.symm.trans (same.pc.trans two.pc)
  cases eq
  exact BlsFp2SquareStandard.RISCV64.public_trace one two same

private theorem add_public {a b : Addr} (one : BlsFp2AddStandard.RISCV64.Resources a)
    (two : BlsFp2AddStandard.RISCV64.Resources b) (same : BlsFp2AddStandard.RISCV64.SamePublic one.cpu two.cpu) :
    BlsFp2AddStandard.RISCV64.trace one.cpu = BlsFp2AddStandard.RISCV64.trace two.cpu := by
  have eq := one.pc.symm.trans (same.pc.trans two.pc)
  cases eq
  exact BlsFp2AddStandard.RISCV64.public_trace one two same

private theorem sub_public {a b : Addr} (one : BlsFp2SubStandard.RISCV64.Resources a)
    (two : BlsFp2SubStandard.RISCV64.Resources b) (same : BlsFp2SubStandard.RISCV64.SamePublic one.cpu two.cpu) :
    BlsFp2SubStandard.RISCV64.trace one.cpu = BlsFp2SubStandard.RISCV64.trace two.cpu := by
  have eq := one.pc.symm.trans (same.pc.trans two.pc)
  cases eq
  exact BlsFp2SubStandard.RISCV64.public_trace one two same

private theorem mulfp_public {a b : Addr} (one : BlsFp2MulFpStandard.RISCV64.Resources a)
    (two : BlsFp2MulFpStandard.RISCV64.Resources b) (same : BlsFp2MulFpStandard.RISCV64.SamePublic one.cpu two.cpu) :
    BlsFp2MulFpStandard.RISCV64.trace one.cpu = BlsFp2MulFpStandard.RISCV64.trace two.cpu := by
  have eq := one.pc.symm.trans (same.pc.trans two.pc)
  cases eq
  exact BlsFp2MulFpStandard.RISCV64.public_trace one two same

theorem Call.public_trace (c : Call k start l own s stage) (e : Call k other l own t stage)
    (base : start.pc = other.pc) (link : s.reg 1 = t.reg 1) : events stage.op s = events stage.op t := by
  have pc : s.pc = t.pc := by rw [c.pc,e.pc]; simp only [anchor,base]
  have sp := c.stack.trans e.stack.symm
  have dest := c.output.trans e.output.symm
  have first := c.first.trans e.first.symm
  have second := c.secondArg.trans e.secondArg.symm
  obtain ⟨op,a,b,d⟩ := stage
  cases op with
  | mul =>
    exact mul_public (BlsFp2MulStandard.RISCV64.clipped (Mul.resources c))
      (BlsFp2MulStandard.RISCV64.clipped (Mul.resources e)) ⟨pc,sp,dest,first,second,link⟩
  | square =>
    exact square_public (BlsFp2SquareStandard.RISCV64.clipped (Square.resources c))
      (BlsFp2SquareStandard.RISCV64.clipped (Square.resources e)) ⟨pc,sp,dest,first,link⟩
  | add => exact add_public (Add.resources c) (Add.resources e) ⟨pc,sp,link,first,second,dest⟩
  | sub => exact sub_public (Sub.resources c) (Sub.resources e) ⟨pc,sp,link,first,second,dest⟩
  | scaleX =>
    exact mulfp_public (Scale.resources (y := false) c) (Scale.resources (y := false) e)
      ⟨pc,sp,link,first,second,dest⟩
  | scaleY =>
    exact mulfp_public (Scale.resources (y := true) c) (Scale.resources (y := true) e)
      ⟨pc,sp,link,first,second,dest⟩
  | neg =>
    exact BlsFp2NegStandard.RISCV64.public_trace (Neg.resources c).1 (Neg.resources e).1
      ⟨pc,sp,link,dest,first⟩

#print axioms events_count
#print axioms Call.run
#print axioms Call.public_trace

end Crypto.BlsMiller.RISCV64
