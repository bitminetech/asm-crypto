import Proofs.BlsMillerLoop.RISCVFieldEntry

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.Baseline (BorrowScope)

structure FieldResult (b : Buffers) (k : Stack) (s t : Crypto.RISCV64.CPU) (sq : Bool) : Prop where
  returned : Returned s t
  effect : FieldEffect b k (memory s) (memory t)
  value : if sq then
    BlsFp12Square.RISCV64.outputValue s t = BlsFp12Square.reference (BlsFp12Square.RISCV64.inputValue s)
    else BlsFp12MulLineStandard.RISCV64.outputValue s t =
      BlsFp12MulLineStandard.reference (BlsFp12MulLineStandard.RISCV64.inputValue s)

variable {b : Buffers} {k : Stack} {s t : Crypto.RISCV64.CPU} {base : Word} {v : Crypto.BlsMillerLoop.State}
  {f : Fp12} {add : Bool} {r : Row} {left right : List Row} {m out : Arm64.Memory}

theorem FieldResult.squared (res : FieldResult b k s t true)
    (a : SquareArgs b s) (h : Holds b (memory s) v) (frame : Frame b k.full) (fits : k.fits)
    (copy : CopyBack b b.work (memory t) out) : Impact b k (memory s) out ∧ Holds b out (square v) := by
  obtain ⟨impact,entries⟩ := res.effect.copy copy fits frame
  exact ⟨impact,a.complete h frame.buffers entries res.value copy.value⟩

theorem FieldResult.multiplied (res : FieldResult b k s t false)
    (a : MultiplyArgs b s) (prev : Walk b m add left (r::right) f)
    (h : Pending b (memory s) add left right r f) (frame : Frame b k.full) (fits : k.fits)
    (copy : CopyBack b b.temp (memory t) out) :
    Impact b k (memory s) out ∧ Walk b out add (left ++ [r]) right f := by
  obtain ⟨impact,entries⟩ := res.effect.copy copy fits frame
  exact ⟨impact,a.complete h prev frame.buffers entries res.value copy.value⟩

theorem SquareArgs.post {c : BlsFp12Square.RISCV64.Invocation base}
    (a : SquareArgs b s) (frame : Frame b k.full) (fits : k.fits)
    (top : s.reg 2 = k.child) (room : 2528 ≤ k.depth) (eq : c.cpu = squareView s)
    (res : BlsFp12Square.RISCV64.SerialResult c (view (BlsFp12Square.RISCV64.scope s) t))
    (keep : ∀ p, ¬(BlsFp12Square.RISCV64.scope s).exclusive p → t.mem.cells p = s.mem.cells p) :
    FieldResult b k s t true := by
  have returned := returned_square res
  have value := res.value
  rw [eq] at returned value
  refine ⟨⟨⟨
    returned.kept.s9,returned.kept.s20,returned.kept.s23,
    returned.kept.s18,returned.kept.s19,returned.kept.s21,
    returned.kept.s22,returned.kept.s24,returned.kept.s25,
    returned.kept.s3,returned.kept.s4,returned.kept.s8,
    returned.kept.s26,returned.kept.s27⟩,returned.pc,returned.sp⟩,?_,?_⟩
  · refine field_effect fits frame frame.buffers.square.2 room ?_
    intro p noDst noStack
    have loc : BlsFp12Square.RISCV64.frame s = stackRegion k.child 2528 := by rw [square_stack,top]
    have target : BlsFp12Square.RISCV64.outputArea s = b.squareOut := a.areas.2
    rw [← loc] at noStack
    rw [← target] at noDst
    exact keep p (fun hit => hit.elim noDst noStack)
  · simp only [BlsFp12Square.RISCV64.inputValue,BlsFp12Square.RISCV64.outputValue,
      squareView,BlsFp12Mul.element,BlsFp12Mul.values,view_fp6] at value
    exact value

theorem MultiplyArgs.post {c : BlsFp12MulLineStandard.RISCV64.Invocation base}
    (a : MultiplyArgs b s) (frame : Frame b k.full) (fits : k.fits)
    (top : s.reg 2 = k.child) (room : 1840 ≤ k.depth) (eq : c.cpu = lineView s)
    (res : BlsFp12MulLineStandard.RISCV64.SerialResult c (view (BlsFp12MulLineStandard.RISCV64.scope s) t))
    (keep : ∀ p, ¬(BlsFp12MulLineStandard.RISCV64.scope s).exclusive p → t.mem.cells p = s.mem.cells p) :
    FieldResult b k s t false := by
  have returned := returned_multiply res
  have value := res.value
  rw [eq] at returned value
  refine ⟨⟨⟨
    returned.kept.s9,returned.kept.s20,returned.kept.s23,
    returned.kept.s18,returned.kept.s19,returned.kept.s21,
    returned.kept.s22,returned.kept.s24,returned.kept.s25,
    returned.kept.s3,returned.kept.s4,returned.kept.s8,
    returned.kept.s26,returned.kept.s27⟩,returned.pc,returned.sp⟩,?_,?_⟩
  · refine field_effect fits frame frame.buffers.mul.2 room ?_
    intro p noDst noStack
    have loc : BlsFp12MulLineStandard.RISCV64.frame s = stackRegion k.child 1840 := by rw [mullinestandard_stack,top]
    have target : BlsFp12MulLineStandard.RISCV64.outputArea s = b.mulOut := a.areas.2
    rw [← loc] at noStack
    rw [← target] at noDst
    exact keep p (fun hit => hit.elim noDst noStack)
  · have inputs : BlsFp12MulLineStandard.RISCV64.inputValue (lineView s) =
        BlsFp12MulLineStandard.RISCV64.inputValue s := by
      funext j
      simp only [BlsFp12MulLineStandard.RISCV64.inputValue,lineView,view_fp6]
      rfl
    rw [inputs] at value
    simp only [BlsFp12MulLineStandard.RISCV64.outputValue,view_fp6] at value
    exact value

#print axioms FieldResult.squared
#print axioms FieldResult.multiplied
#print axioms SquareArgs.post
#print axioms MultiplyArgs.post

end Crypto.BlsMillerLoop.RISCV64
