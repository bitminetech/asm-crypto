import Proofs.BlsMillerLoop.ARMCall
import Proofs.BlsMillerLoop.ARMArguments
import Proofs.BlsMillerLoop.ARMField
import Proofs.BlsMillerLoop.Dispatch

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMiller (Inputs)

variable {s t start : Arm64.State} {b : Buffers} {len : Word} {left right : List Row}
  {r : Row} {f : Fp12} {add : Bool} {v : Crypto.BlsMillerLoop.State}
  (base : Word) (site : Nat) (delta : Int)

theorem Prepared.child (h : Prepared s t len) (top : s.sp = (ARM64.stack start).body) :
    (entered base site delta t).sp = (ARM64.stack start).child := by
  rw [call_sp,h.stack,top]
  simp [Stack.child,ARM64.stack]

theorem Prepared.dispatch (h : Prepared s t len) (_top : s.sp = (ARM64.stack start).body)
    (_fits : (ARM64.stack start).fits) :
    Dispatch (ARM64.stack start) (ARM64.memory s) (ARM64.memory (entered base site delta t)) := by
  intro p _
  change t.mem.cells p = s.mem.cells p
  rw [h.memory]

theorem Prepared.double (h : Prepared s t len) (top : s.sp = (ARM64.stack start).body)
    (fits : (ARM64.stack start).fits) (frame : Frame b (ARM64.stack start).full)
    (args : DoubleArgs b left.length t) (walk : Walk b (ARM64.memory s) false left (r::right) f) :
    let u := entered base site delta t
    Walk b (ARM64.memory u) false left (r::right) f ∧
      Inputs (BlsMillerDouble.ARM64.locations u) (ARM64.memory u) := by
  have next := (h.dispatch base site delta top fits).walk fits frame walk
  exact ⟨next,(args.called base site delta).inputs next⟩

theorem Prepared.addition (h : Prepared s t len) (top : s.sp = (ARM64.stack start).body)
    (fits : (ARM64.stack start).fits) (frame : Frame b (ARM64.stack start).full)
    (args : AddArgs b left.length t) (walk : Walk b (ARM64.memory s) true left (r::right) f) :
    let u := entered base site delta t
    Walk b (ARM64.memory u) true left (r::right) f ∧
      Inputs (BlsMillerAdd.ARM64.locations u) (ARM64.memory u) := by
  have next := (h.dispatch base site delta top fits).walk fits frame walk
  exact ⟨next,(args.called base site delta).inputs next⟩

theorem SquareArgs.called (h : SquareArgs b t) :
    SquareArgs b (entered base site delta t) :=
  ⟨h.input,h.result⟩

theorem Prepared.square (h : Prepared s t len) (top : s.sp = (ARM64.stack start).body)
    (fits : (ARM64.stack start).fits) (frame : Frame b (ARM64.stack start).full)
    (args : t.readReg64 .x0 = b.f ∧ t.readReg64 .x1 = b.work)
    (value : Holds b (ARM64.memory s) v) :
    let u := entered base site delta t
    SquareArgs b u ∧ Holds b (ARM64.memory u) v :=
  ⟨SquareArgs.called base site delta ⟨args.1,args.2⟩,
    (h.dispatch base site delta top fits).holds fits frame value⟩

theorem MultiplyArgs.called (h : MultiplyArgs b t) :
    MultiplyArgs b (entered base site delta t) :=
  ⟨h.input,h.line,h.result⟩

theorem Prepared.multiply (h : Prepared s t len) (top : s.sp = (ARM64.stack start).body)
    (fits : (ARM64.stack start).fits) (frame : Frame b (ARM64.stack start).full)
    (args : t.readReg64 .x0 = b.f ∧ t.readReg64 .x1 = b.work ∧ t.readReg64 .x2 = b.temp)
    (count : left.length + (right.length + 1) = b.count)
    (value : Pending b (ARM64.memory s) add left right r f) :
    let u := entered base site delta t
    MultiplyArgs b u ∧ Pending b (ARM64.memory u) add left right r f ∧
      BlsFp12MulLineStandard.canonicalInputs (BlsFp12MulLineStandard.ARM64.inputValue u) := by
  have a : MultiplyArgs b t := ⟨args.1,args.2.1,args.2.2⟩
  have next := (h.dispatch base site delta top fits).pending fits frame count value
  have ports := a.called base site delta
  exact ⟨ports,next,ports.canonical next⟩

#print axioms Prepared.child
#print axioms Prepared.dispatch
#print axioms Prepared.double
#print axioms Prepared.addition
#print axioms SquareArgs.called
#print axioms Prepared.square
#print axioms MultiplyArgs.called
#print axioms Prepared.multiply

end Crypto.BlsMillerLoop.ARM64
