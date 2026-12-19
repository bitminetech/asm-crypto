import Proofs.BlsMillerLoop.Stack
import Proofs.BlsMillerDouble.RISCVCapture
import Proofs.BlsMillerAdd.RISCVCapture
import Proofs.BlsFp12Square.RISCVInvocation
import Proofs.BlsFp12MulLineStandard.RISCVInvocation

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMiller (Geometry Layout Grants)

def buffers (s : Crypto.RISCV64.CPU) : Buffers :=
  ⟨s.reg 10,s.reg 11,(s.reg 12).toNat,s.reg 13⟩

def stack (s : Crypto.RISCV64.CPU) : Stack := ⟨s.reg 2,112,0,2784⟩

variable {s : Crypto.RISCV64.CPU} {b : Buffers} {i : Nat} {k : Stack}

theorem stack_total (s : Crypto.RISCV64.CPU) : (stack s).size = 2896 := rfl

structure DoubleArgs (b : Buffers) (i : Nat) (s : Crypto.RISCV64.CPU) : Prop where
  state : s.reg 10 = b.row i + 288#64
  scalar : s.reg 11 = b.row i + 192#64
  line : s.reg 12 = b.work

theorem DoubleArgs.row (h : DoubleArgs b i s) (hi : i < b.count) :
    AtRow b i (BlsMillerDouble.RISCV64.locations s) :=
  ⟨hi,h.state,h.scalar,(by intro bad;cases bad),h.line⟩

theorem double_geometry (s : Crypto.RISCV64.CPU) : Geometry (BlsMillerDouble.RISCV64.locations s) 816 := by
  constructor
  · simp only [BlsMillerDouble.RISCV64.locations,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · change 768 ≤ 816;decide
  · change 0 < 384;decide

theorem double_stack (s : Crypto.RISCV64.CPU) :
    (BlsMillerDouble.RISCV64.locations s).stack 816 = stackRegion (s.reg 2) 1200 := rfl

theorem DoubleArgs.grants (h : DoubleArgs b i s) (hi : i < b.count)
    {read write : Word → Prop} (access : Access b k.full read write) (fits : k.fits)
    (top : s.reg 2 = k.child) (room : 1200 ≤ k.depth) :
    Grants (BlsMillerDouble.RISCV64.locations s) 816 read write := by
  apply (h.row hi).grants access (double_geometry s)
  · rw [double_stack,top];exact Stack.child_valid fits room
  · rw [double_stack,top];exact Stack.child_in fits room

structure AddArgs (b : Buffers) (i : Nat) (s : Crypto.RISCV64.CPU) : Prop where
  state : s.reg 10 = b.row i + 288#64
  affine : s.reg 11 = b.row i
  scalar : s.reg 12 = b.row i + 192#64
  line : s.reg 13 = b.work

theorem AddArgs.row (h : AddArgs b i s) (hi : i < b.count) :
    AtRow b i (BlsMillerAdd.RISCV64.locations s) :=
  ⟨hi,h.state,h.scalar,fun _ => h.affine,h.line⟩

theorem add_geometry (s : Crypto.RISCV64.CPU) : Geometry (BlsMillerAdd.RISCV64.locations s) 720 := by
  constructor
  · simp only [BlsMillerAdd.RISCV64.locations,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · change 672 ≤ 720;decide
  · change 0 < 2064;decide

theorem add_stack (s : Crypto.RISCV64.CPU) :
    (BlsMillerAdd.RISCV64.locations s).stack 720 = stackRegion (s.reg 2) 2784 := rfl

theorem AddArgs.grants (h : AddArgs b i s) (hi : i < b.count)
    {read write : Word → Prop} (access : Access b k.full read write) (fits : k.fits)
    (top : s.reg 2 = k.child) (room : 2784 ≤ k.depth) :
    Grants (BlsMillerAdd.RISCV64.locations s) 720 read write := by
  apply (h.row hi).grants access (add_geometry s)
  · rw [add_stack,top];exact Stack.child_valid fits room
  · rw [add_stack,top];exact Stack.child_in fits room

theorem square_stack (s : Crypto.RISCV64.CPU) : BlsFp12Square.RISCV64.frame s = stackRegion (s.reg 2) 2528 := rfl

theorem mullinestandard_stack (s : Crypto.RISCV64.CPU) : BlsFp12MulLineStandard.RISCV64.frame s = stackRegion (s.reg 2) 1840 := rfl

theorem stack_room (s : Crypto.RISCV64.CPU) :
    1200 ≤ (stack s).depth ∧ 2784 ≤ (stack s).depth ∧
    2528 ≤ (stack s).depth ∧ 1840 ≤ (stack s).depth := by
  change 1200 ≤ 2784 ∧ 2784 ≤ 2784 ∧ 2528 ≤ 2784 ∧ 1840 ≤ 2784
  decide

#print axioms stack_total
#print axioms DoubleArgs.row
#print axioms double_geometry
#print axioms double_stack
#print axioms DoubleArgs.grants
#print axioms AddArgs.row
#print axioms add_geometry
#print axioms add_stack
#print axioms AddArgs.grants
#print axioms square_stack
#print axioms mullinestandard_stack
#print axioms stack_room

end Crypto.BlsMillerLoop.RISCV64
