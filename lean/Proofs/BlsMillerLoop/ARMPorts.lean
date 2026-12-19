import Proofs.BlsMillerLoop.Stack
import Proofs.BlsMillerDouble.ARMCapture
import Proofs.BlsMillerAdd.ARMCapture
import Proofs.BlsFp12Square.ARMInvocation
import Proofs.BlsFp12MulLineStandard.ARMInvocation

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMiller (Geometry Layout Grants)

def buffers (s : Arm64.State) : Buffers :=
  ⟨s.readReg64 .x0,s.readReg64 .x1,(s.readReg64 .x2).toNat,s.readReg64 .x3⟩

def stack (s : Arm64.State) : Stack := ⟨s.sp,96,0,2816⟩

variable {s : Arm64.State} {b : Buffers} {i : Nat} {k : Stack}

theorem stack_total (s : Arm64.State) : (stack s).size = 2912 := rfl

structure DoubleArgs (b : Buffers) (i : Nat) (s : Arm64.State) : Prop where
  state : s.readReg64 .x0 = b.row i + 288#64
  scalar : s.readReg64 .x1 = b.row i + 192#64
  line : s.readReg64 .x2 = b.work

theorem DoubleArgs.row (h : DoubleArgs b i s) (hi : i < b.count) :
    AtRow b i (BlsMillerDouble.ARM64.locations s) :=
  ⟨hi,h.state,h.scalar,(by intro bad;cases bad),h.line⟩

theorem double_geometry (s : Arm64.State) : Geometry (BlsMillerDouble.ARM64.locations s) 864 := by
  constructor
  · simp only [BlsMillerDouble.ARM64.locations,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · change 768 ≤ 864;decide
  · change 0 < 384;decide

theorem double_stack (s : Arm64.State) :
    (BlsMillerDouble.ARM64.locations s).stack 864 = stackRegion (s.sp) 1248 := rfl

theorem DoubleArgs.grants (h : DoubleArgs b i s) (hi : i < b.count)
    {read write : Word → Prop} (access : Access b k.full read write) (fits : k.fits)
    (top : s.sp = k.child) (room : 1248 ≤ k.depth) :
    Grants (BlsMillerDouble.ARM64.locations s) 864 read write := by
  apply (h.row hi).grants access (double_geometry s)
  · rw [double_stack,top];exact Stack.child_valid fits room
  · rw [double_stack,top];exact Stack.child_in fits room

structure AddArgs (b : Buffers) (i : Nat) (s : Arm64.State) : Prop where
  state : s.readReg64 .x0 = b.row i + 288#64
  affine : s.readReg64 .x1 = b.row i
  scalar : s.readReg64 .x2 = b.row i + 192#64
  line : s.readReg64 .x3 = b.work

theorem AddArgs.row (h : AddArgs b i s) (hi : i < b.count) :
    AtRow b i (BlsMillerAdd.ARM64.locations s) :=
  ⟨hi,h.state,h.scalar,fun _ => h.affine,h.line⟩

theorem add_geometry (s : Arm64.State) : Geometry (BlsMillerAdd.ARM64.locations s) 768 := by
  constructor
  · simp only [BlsMillerAdd.ARM64.locations,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · change 672 ≤ 768;decide
  · change 0 < 2048;decide

theorem add_stack (s : Arm64.State) :
    (BlsMillerAdd.ARM64.locations s).stack 768 = stackRegion (s.sp) 2816 := rfl

theorem AddArgs.grants (h : AddArgs b i s) (hi : i < b.count)
    {read write : Word → Prop} (access : Access b k.full read write) (fits : k.fits)
    (top : s.sp = k.child) (room : 2816 ≤ k.depth) :
    Grants (BlsMillerAdd.ARM64.locations s) 768 read write := by
  apply (h.row hi).grants access (add_geometry s)
  · rw [add_stack,top];exact Stack.child_valid fits room
  · rw [add_stack,top];exact Stack.child_in fits room

theorem square_stack (s : Arm64.State) : BlsFp12Square.ARM64.frame s = stackRegion (s.sp) 2416 := rfl

theorem mullinestandard_stack (s : Arm64.State) : BlsFp12MulLineStandard.ARM64.frame s = stackRegion (s.sp) 1744 := rfl

theorem stack_room (s : Arm64.State) :
    1248 ≤ (stack s).depth ∧ 2816 ≤ (stack s).depth ∧
    2416 ≤ (stack s).depth ∧ 1744 ≤ (stack s).depth := by
  change 1248 ≤ 2816 ∧ 2816 ≤ 2816 ∧ 2416 ≤ 2816 ∧ 1744 ≤ 2816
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

end Crypto.BlsMillerLoop.ARM64
