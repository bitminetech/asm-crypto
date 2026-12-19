import Proofs.BlsMillerLoop.RISCVFieldView

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read64)
open Crypto.BlsFp6Neg (readFp6 readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (stackRegion)

structure FieldRAM (b : Buffers) (k : Stack) : Prop where
  accumulator : RAMWindow b.f 576
  scratch : RAMWindow b.work 1056
  stack : RAMWindow k.full.base k.size

variable {b : Buffers} {k : Stack} {s start : CPU} {m : Arm64.Memory} {n : Nat}

theorem FieldRAM.child (d : FieldRAM b k) (fit : n ≤ k.depth) (positive : 0 < n) :
    RAMWindow (stackRegion k.child n).base n := by
  rw [← Stack.slice_child fit]
  exact d.stack.offset (k := k.depth-n) (by unfold Stack.size;omega) positive

theorem FieldRAM.inputs (d : FieldRAM b k) (v : FieldReady b k start s) (j : Fin 3) :
    Window (b.mulIn j) := by
  refine ⟨(v.access.frame.buffers.inputs j).1,v.aligned.mulIn j,?_⟩
  fin_cases j
  · exact d.accumulator.prefix (by decide : 288 ≤ 576)
  · exact d.accumulator.offset (k := 288) (by decide : 288+288 ≤ 576) (by decide : 0 < 288)
  · exact d.scratch.prefix (by decide : 288 ≤ 1056)

theorem FieldRAM.product (d : FieldRAM b k) (v : FieldReady b k start s) :
    Window b.mulOut :=
  ⟨v.access.frame.buffers.mul.1,v.aligned.temp,
    d.scratch.offset (k := 288) (by decide : 288+576 ≤ 1056) (by decide : 0 < 576)⟩

theorem FieldRAM.squareInput (d : FieldRAM b k) (v : FieldReady b k start s) :
    Window b.output := ⟨v.access.frame.buffers.output,v.aligned.acc,d.accumulator⟩

theorem FieldRAM.squareOutput (d : FieldRAM b k) (v : FieldReady b k start s) :
    Window b.squareOut := ⟨v.access.frame.buffers.square.1,v.aligned.work,
      d.scratch.prefix (by decide : 576 ≤ 1056)⟩

theorem view_limbs (scope : BorrowScope) (s : CPU) (p : Word) :
    readLimbs (view scope s).mem p = readWords s.mem p := by
  simp only [readLimbs,view_mem,restricted_read64]
  rfl

theorem view_fp6 (scope : BorrowScope) (s : CPU) (p : Word) :
    readFp6 (view scope s).mem p = readFp6 s.mem p := by
  simp only [readFp6,readFp2,readWords,view_mem,restricted_read64]

theorem view_square (s : CPU) (i : Fin 2) :
    BlsFp12Square.coefficients (BlsFp12Square.RISCV64.layout (squareView s)) (squareView s).mem .input i =
      BlsFp12Square.coefficients (BlsFp12Square.RISCV64.layout s) (memory s) .input i :=
  view_fp6 (BlsFp12Square.RISCV64.scope s) s _

theorem view_line (s : CPU) (i : Fin 3 × Fin 3) :
    BlsFp12MulLineStandard.RISCV64.read (BlsFp12MulLineStandard.RISCV64.layout (lineView s))
      (lineView s).mem (.input i) =
    BlsFp12MulLineStandard.RISCV64.read (BlsFp12MulLineStandard.RISCV64.layout s) s.mem (.input i) := by
  change BlsFp12MulLineStandard.RISCV64.read (BlsFp12MulLineStandard.RISCV64.layout s)
    (lineView s).mem (.input i) = _
  simp only [BlsFp12MulLineStandard.RISCV64.read,lineView,readLimbs,view_mem,restricted_read64]

#print axioms FieldRAM.child
#print axioms FieldRAM.inputs
#print axioms FieldRAM.product
#print axioms FieldRAM.squareInput
#print axioms FieldRAM.squareOutput
#print axioms view_limbs
#print axioms view_fp6
#print axioms view_square
#print axioms view_line

end Crypto.BlsMillerLoop.RISCV64
