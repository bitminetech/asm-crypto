import Proofs.BlsMillerLoop.RISCVCarry
import Proofs.BlsMillerLoop.Impact

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.HMACSHA256 (stackRegion)

variable {s t : Crypto.RISCV64.CPU} {b : Buffers} {k : Stack} {base : Word} {left right : List Row}
  {r : Row} {f : Fp12} {add : Bool} {m out : Arm64.Memory} {v : Crypto.BlsMillerLoop.State}

theorem DoubleArgs.consume (a : DoubleArgs b left.length s)
    (h : Walk b (memory s) false left (r::right) f) (frame : Frame b k.full) (fits : k.fits)
    (top : s.reg 2 = k.child) (room : 1200 ≤ k.depth)
    (res : BlsMillerDouble.RISCV64.Outcome s t)
    (kept : ∀ p, ¬BlsMiller.owned (BlsMillerDouble.RISCV64.locations s) 816 p →
      (memory t).cells p = (memory s).cells p) :
    Returned s t ∧ Impact b k (memory s) (memory t) ∧
      Pending b (memory t) false left right r f :=
  ⟨returned_double res,(a.row h.position).impact fits frame
    (by rw [double_stack,top]) room kept,a.result h frame fits top room res kept⟩

theorem AddArgs.consume (a : AddArgs b left.length s)
    (h : Walk b (memory s) true left (r::right) f) (frame : Frame b k.full) (fits : k.fits)
    (top : s.reg 2 = k.child) (room : 2784 ≤ k.depth)
    (res : BlsMillerAdd.RISCV64.Outcome s t)
    (kept : ∀ p, ¬BlsMiller.owned (BlsMillerAdd.RISCV64.locations s) 720 p →
      (memory t).cells p = (memory s).cells p) :
    Returned s t ∧ Impact b k (memory s) (memory t) ∧
      Pending b (memory t) true left right r f :=
  ⟨returned_add res,(a.row h.position).impact fits frame
    (by rw [add_stack,top]) room kept,a.result h frame fits top room res kept⟩

theorem SquareArgs.effect {c : BlsFp12Square.RISCV64.Invocation base}
    (a : SquareArgs b c.cpu) (frame : Frame b k.full) (fits : k.fits)
    (top : c.cpu.reg 2 = k.child) (room : 2528 ≤ k.depth)
    (res : BlsFp12Square.RISCV64.SerialResult c t) :
    FieldEffect b k (memory c.cpu) (memory t) := by
  refine field_effect fits frame frame.buffers.square.2 room ?_
  intro p noDst noStack
  have loc : BlsFp12Square.RISCV64.frame c.cpu = stackRegion k.child 2528 := by rw [square_stack,top]
  rw [← loc] at noStack
  have target : BlsFp12Square.RISCV64.outputArea c.cpu = b.squareOut := a.areas.2
  rw [← target] at noDst
  exact res.frame p noStack noDst

theorem SquareArgs.consume {c : BlsFp12Square.RISCV64.Invocation base}
    (a : SquareArgs b c.cpu) (frame : Frame b k.full) (fits : k.fits)
    (top : c.cpu.reg 2 = k.child) (room : 2528 ≤ k.depth)
    (res : BlsFp12Square.RISCV64.SerialResult c t) (copy : CopyBack b b.work (memory t) out)
    (h : Holds b (memory c.cpu) v) :
    Returned c.cpu t ∧ Impact b k (memory c.cpu) out ∧ Holds b out (square v) := by
  obtain ⟨impact,entries⟩ := (a.effect frame fits top room res).copy copy fits frame
  exact ⟨returned_square res,impact,
    a.complete h frame.buffers entries res.value copy.value⟩

theorem MultiplyArgs.effect {c : BlsFp12MulLineStandard.RISCV64.Invocation base}
    (a : MultiplyArgs b c.cpu) (frame : Frame b k.full) (fits : k.fits)
    (top : c.cpu.reg 2 = k.child) (room : 1840 ≤ k.depth)
    (res : BlsFp12MulLineStandard.RISCV64.SerialResult c t) :
    FieldEffect b k (memory c.cpu) (memory t) := by
  refine field_effect fits frame frame.buffers.mul.2 room ?_
  intro p noDst noStack
  have loc : BlsFp12MulLineStandard.RISCV64.frame c.cpu = stackRegion k.child 1840 := by rw [mullinestandard_stack,top]
  rw [← loc] at noStack
  have target : BlsFp12MulLineStandard.RISCV64.outputArea c.cpu = b.mulOut := a.areas.2
  rw [← target] at noDst
  exact res.frame p noStack noDst

theorem MultiplyArgs.consume {c : BlsFp12MulLineStandard.RISCV64.Invocation base}
    (a : MultiplyArgs b c.cpu) (frame : Frame b k.full) (fits : k.fits)
    (top : c.cpu.reg 2 = k.child) (room : 1840 ≤ k.depth)
    (res : BlsFp12MulLineStandard.RISCV64.SerialResult c t) (copy : CopyBack b b.temp (memory t) out)
    (prev : Walk b m add left (r::right) f)
    (h : Pending b (memory c.cpu) add left right r f) :
    Returned c.cpu t ∧ Impact b k (memory c.cpu) out ∧
      Walk b out add (left ++ [r]) right f := by
  obtain ⟨impact,entries⟩ := (a.effect frame fits top room res).copy copy fits frame
  exact ⟨returned_multiply res,impact,
    a.complete h prev frame.buffers entries res.value copy.value⟩

#print axioms DoubleArgs.consume
#print axioms AddArgs.consume
#print axioms SquareArgs.effect
#print axioms SquareArgs.consume
#print axioms MultiplyArgs.effect
#print axioms MultiplyArgs.consume

end Crypto.BlsMillerLoop.RISCV64
